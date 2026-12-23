/-
Other orientations of the edges commute with the insertion of a tube on coloured graphs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandReorient
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeNetVertex

/-!
# The tube and the orientations of the edges

Reading the strands of a coloured graph for other orientations of the edges, also of edges on
the two discs, commutes with the insertion of a tube between the discs: the vertex of the tube
is natural in the legs of the discs.

## Main results

* `tubeNet_extendedReorient`: the square commutes.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {f g : F} (o : Orientation M) (h : f ≠ g)
  (Y : F → Option (Center C)) {z₁ z₂ : Center C} (hf : Y f = some z₁) (hg : Y g = some z₂)
  (π : z₂ ⊗ z₁ ⟶ 𝟙_ (Center C))

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Strands of equal signs and colours are re-read alike. -/
theorem reverseLeg_congr {s s' u u' a a' : Bool} (hs : s = u) (hs' : s' = u') (ha : a = a')
    (e : (s == s') = a) (e' : (u == u') = a') {Z Z' : C} (hZ : Z = Z')
    (p : signed s Z = signed u Z')
    (q : signed s' (cond a Z (Zᘁ : C)) = signed u' (cond a' Z' (Z'ᘁ : C))) :
    (reverseLeg s s' a e Z).hom ≫ eqToHom q = eqToHom p ≫ (reverseLeg u u' a' e' Z').hom := by
  subst hs hs' ha hZ
  simp

variable [IsAlgClosed k] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

omit [IsSpherical C] in
/-- **Other orientations of the edges commute with the insertion of a tube.** -/
theorem tubeNet_extendedReorient (p : Orientation M)
    (x : extendedSpace k C M o base.1 (leftDualColours Y)) :
    extendedReorient k (tubeMap M base h) (tubeOrientation base o h) (tubeOrientation base p h)
        (tubeBase M base h).1 _ (tubeNet o h Y k hf hg π r x) =
      tubeNet p h Y k hf hg π r (extendedReorient k M o p base.1 (leftDualColours Y) x) := by
  classical
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let _ := Fintype.ofFinite (SimpleClass C)
  let L := (extendedReorient k (tubeMap M base h) (tubeOrientation base o h)
    (tubeOrientation base p h) (tubeBase M base h).1
      (leftDualColours (tubeColours f g Y))).toLinearMap
  suffices key : L ∘ₗ tubeNet o h Y k hf hg π r = tubeNet p h Y k hf hg π r ∘ₗ
      (extendedReorient k M o p base.1 (leftDualColours Y)).toLinearMap from
    LinearMap.congr_fun key x
  refine extendedHom_ext fun X ψ => ?_
  refine (congrArg L (tubeNet_mk o h Y k hf hg π r X ψ)).trans ((map_sum L _ _).trans
    (Eq.trans ?_ ((congrArg (tubeNet p h Y k hf hg π r)
      (extendedReorient_mk k M o p base.1 _ X ψ)).trans (tubeNet_mk p h Y k hf hg π r _ _)).symm))
  refine Finset.sum_congr rfl fun κ _ =>
    (map_smul L (r.1 κ ^ 2) _).trans (congrArg (r.1 κ ^ 2 • ·) ?_)
  refine (extendedReorient_mk k (tubeMap M base h) _ _ _ _ _ _).trans ?_
  have hag : ∀ e, agree (tubeMap M base h) (tubeOrientation base o h) (tubeOrientation base p h)
      (Sum.inl e) = agree M o p e := fun e => by
    obtain ⟨d, rfl⟩ := M.edge_surjective e
    rw [show (Sum.inl (M.edge d) : E ⊕ PUnit.{t + 1}) = (tubeMap M base h).edge (Sum.inl d)
      from rfl, ← beq_eq_agree, ← beq_eq_agree]
    rfl
  have hnew : agree (tubeMap M base h) (tubeOrientation base o h) (tubeOrientation base p h)
      (Sum.inr PUnit.unit) = true := by
    rw [show (Sum.inr PUnit.unit : E ⊕ PUnit.{t + 1}) = (tubeMap M base h).edge (Sum.inr false)
      from rfl, ← beq_eq_agree]
    rfl
  have hX : reverseColour (tubeMap M base h) (tubeOrientation base o h) (tubeOrientation base p h)
      (Sum.elim X fun _ => κ.out) = Sum.elim (reverseColour M o p X) fun _ => κ.out :=
    funext fun e => by
      rcases e with e | e
      · rw [reverseColour, hag]
        rfl
      · rw [reverseColour, hnew]
        rfl
  refine extendedMk_eq_extendedMk_of_eqToHom k _ hX _ _ fun a q => ?_
  by_cases ha : a = ⟨f, h⟩
  · subst ha
    let B := leg (tubeMap M base h) (tubeOrientation base p h)
      (Sum.elim (reverseColour M o p X) fun _ => κ.out)
    have hB : ∀ z, leg (tubeMap M base h) (tubeOrientation base p h)
        (reverseColour (tubeMap M base h) (tubeOrientation base o h) (tubeOrientation base p h)
          (Sum.elim X fun _ => κ.out)) z = B z := fun z =>
      congrArg (signed _) (congrFun hX _)
    let G := fun z => (reverseLegIso (tubeMap M base h) (tubeOrientation base o h)
      (tubeOrientation base p h) (Sum.elim X fun _ => κ.out) z).hom ≫ eqToHom (hB z)
    have hold : ∀ d, G (Sum.inl d) = (reverseLegIso M o p X d).hom := fun d =>
      (reverseLeg_congr rfl rfl (hag (M.edge d)) _ (beq_eq_agree M o p d) rfl rfl
        (hB (Sum.inl d))).trans (Category.id_comp _)
    have hnew' : ∀ b, G (Sum.inr b) = 𝟙 _ := fun b => by
      obtain ⟨e, he⟩ := exists_reverseLeg_eq_eqToHom ((tubeOrientation base o h).1 (Sum.inr b))
        ((tubeOrientation base p h).1 (Sum.inr b)) _
        (beq_eq_agree (tubeMap M base h) _ _ (Sum.inr b)) κ.out rfl
      exact (congrArg (· ≫ eqToHom (hB (Sum.inr b))) he).trans
        ((eqToHom_trans e _).trans (eqToHom_refl _ _))
    have hlist : ∀ c, listMap (fun d => G (Sum.inl d)) (walk M (base.1 c)) =
        listMap (fun d => (reverseLegIso M o p X d).hom) (walk M (base.1 c)) := fun c =>
      congrArg (fun u => listMap u (walk M (base.1 c))) (funext hold)
    refine Eq.trans ?_ (tubeVertices_natural (o := o) (o' := p) k h h Y Y hf hg hf hg π X
      (reverseColour M o p X) κ.out ψ
      (fun c => ψ c ≫ listMap (fun d => (reverseLegIso M o p X d).hom) (walk M (base.1 c)))
      (pf := rfl) (pg := rfl) (Category.id_comp _).symm (Category.id_comp _).symm
      (listMap G (walk (tubeMap M base h) (Sum.inl (base.1 f))))
      ((tubeMapWordIso_hom_listMap h G).trans (congrArg (· ≫ _) ?_))).symm
    · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)).trans
        (Category.id_comp _).symm
      exact (listMap_eqToHom_map id _ G (fun z => ⟨rfl, hB z, (Category.id_comp _).symm⟩)
        (List.map_id _) rfl q).trans (Category.id_comp _)
    · exact congrArg₂ (· ⊗ₘ ·) (hlist f) ((congrArg₂ (· ⊗ₘ ·) (hnew' false)
        (congrArg₂ (· ⊗ₘ ·) (hlist g) (hnew' true))).trans
          ((congrArg (𝟙 _ ⊗ₘ ·) (tensorHom_id _ _)).trans (id_tensorHom _ _)))
  · refine (congrArg (fun u => (u ≫ _) ≫ eqToHom q)
      (tubeVertices_of_ne k o h Y hf hg π (Sum.elim X fun _ => κ.out) ψ ha)).trans
      (Eq.trans ?_ (tubeVertices_of_ne k p h Y hf hg π _ _ ha).symm)
    have hw := (walk_tubeMap_of_ne M base h (fun e => ha (Subtype.ext e)) a.2).symm
    have key := listMap_eqToHom_map Sum.inl (fun d => (reverseLegIso M o p X d).hom)
      (fun z => (reverseLegIso (tubeMap M base h) (tubeOrientation base o h)
        (tubeOrientation base p h) (Sum.elim X fun _ => κ.out) z).hom)
      (fun d => ⟨rfl, congrArg (fun b : Bool => signed (p.1 d) (cond b (X (M.edge d))
          ((X (M.edge d))ᘁ : C))) (hag _).symm,
        reverseLeg_congr rfl rfl (hag _).symm _ _ rfl _ _⟩)
      hw (boundaryWord_tubeMap_of_ne o h ha (Sum.elim X fun _ => κ.out))
      (listObj_eq_of_map (fun d => congrArg (fun b : Bool => signed (p.1 d) (cond b (X (M.edge d))
          ((X (M.edge d))ᘁ : C))) (hag _).symm) hw)
    refine ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (ψ a.1 ≫ ·) ?_)
      (Category.assoc _ _ _).symm)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eqToHom q) key.symm).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))

end ShortProofs.TuraevViroExtended
