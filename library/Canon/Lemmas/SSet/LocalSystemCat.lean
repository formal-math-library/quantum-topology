import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.LocalSystem.Fibration
import Canon.Lemmas.InfinityCat.CoherentHorn
import Canon.Lemmas.InfinityCat.CoherentQuasiHorn
import Canon.Lemmas.InfinityCat.CoherentTriangle
import Canon.Lemmas.SSet.UliftUniverse

/-!
# Horns of the ∞-category of local systems

A horn `Λ[n + 2, k]`, `0 < k`, of `LocSys(C)` over a simplex of spaces has a filler if `k` is not
the last vertex or if the comparison edge `L ⟶ f ≫ M` of its last edge is invertible: the horn
and the simplex of spaces give a horn `Λ[n + 3, k]` of the coherent nerve of simplicial sets,
whose missing values lie in the quasicategory `Fun(X₀, C)` and extend along an invertible edge.

## Main result

* `SSet.LocalSystemCat.exists_lift_horn`.
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory CoherentNerve

namespace SSet.LocalSystemCat

/-- Simplices of internal homs are determined by their lifts. -/
theorem raise_injective {X Y : SSet.{u}} {d : SimplexCategoryᵒᵖ} :
    Function.Injective (raise : (sHom X Y).obj d → _) := fun f g h =>
  Functor.functorHom_ext fun n φ => by
    have h' : (raise f).app n φ = (raise g).app n φ := by rw [h]
    ext x
    exact congrArg ULift.down (ConcreteCategory.congr_hom h' ⟨x⟩)

variable (C : QCat.{u + 1})

/-- A simplex of spaces is determined by its image in the coherent nerve of `Spaces C`. -/
theorem inclusion_app_injective (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((inclusion C).app n) := fun s t h =>
  enrichedFunctor_ext_of_sigma fun ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ d v => by
    have key : ∀ {A B A' B' : ObjectProperty.FullSubcategory fun X : SSet.{u} => KanComplex X}
        (f : (sHom A B).obj d) (f' : (sHom A' B').obj d),
        (⟨some A, some B, raise f⟩ : Σ A B : Spaces C, (sHom A B).obj d) =
          ⟨some A', some B', raise f'⟩ →
        (⟨A, B, f⟩ : Σ A B : ObjectProperty.FullSubcategory fun X : SSet.{u} => KanComplex X,
          (sHom A B).obj d) = ⟨A', B', f'⟩ := by
      intro A B A' B' f f' h
      obtain ⟨hA, h⟩ := Sigma.mk.inj h
      obtain rfl := Option.some.inj hA
      obtain ⟨hB, h⟩ := Sigma.mk.inj (eq_of_heq h)
      obtain rfl := Option.some.inj hB
      rw [raise_injective (eq_of_heq h)]
    have hv : v = (v ⋙ path i j) ⋙ path i j := path_ext fun _ => rfl
    rw [hv]
    refine key _ _ ?_
    exact congrArg (fun F : EnrichedFunctor SSet.{u + 1} (SimplicialThickening
      (ULift.{u + 1} (Fin (n.unop.len + 1)))) (Spaces C) => (⟨F.obj ⟨⟨i⟩⟩, F.obj ⟨⟨j⟩⟩,
        (F.map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩).app d (v ⋙ path i j)⟩ : Σ A B : Spaces C, (sHom A B).obj d)) h

/-- The inclusion of the category of small Kan complexes. -/
def space : (ObjectProperty.FullSubcategory fun X : SSet.{u} => KanComplex X) ⥤ Spaces C where
  obj X := some X
  map f := InducedCategory.homMk (uliftFunctor.{u + 1}.map f.hom)

/-- A map from a small Kan complex to `C`, as a map of `Spaces C`. -/
def toTip {C : QCat.{u + 1}} {X : ObjectProperty.FullSubcategory fun X : SSet.{u} => KanComplex X}
    (L : uliftFunctor.{u + 1}.obj X.obj ⟶ C.obj) : (space C).obj X ⟶ none :=
  InducedCategory.homMk L

/-- The inclusion of spaces takes chains of maps to chains of maps. -/
theorem inclusion_ofNerve (d : SimplexCategoryᵒᵖ) (x : ComposableArrows
    (ObjectProperty.FullSubcategory fun X : SSet.{u} => KanComplex X) d.unop.len) :
    (inclusion C).app d ((ofNerve _).app d x) = (ofNerve (Spaces C)).app d (x ⋙ space C) := by
  refine EnrichedFunctor.ext SSet (fun _ => rfl) fun i j => ?_
  refine (Category.comp_id _).trans ?_
  ext d' c
  rfl

variable {C}

/-- A simplex of local systems is determined by its coherent diagram. -/
theorem Simplex.ext_cone {n : SimplexCategoryᵒᵖ} {x y : Simplex C n} (h : x.cone = y.cone) :
    x = y :=
  Simplex.ext (inclusion_app_injective C n (by rw [← x.δ_last_cone, ← y.δ_last_cone, h])) h

/-- The mapping object of two simplicial sets with Kan target is a Kan complex. -/
theorem kanComplex_sHom (X Y : SSet.{u}) [KanComplex Y] : KanComplex (sHom X Y) :=
  inferInstanceAs (KanComplex ((ihom X).obj Y))

/-- The mapping object of two simplicial sets whose target is a quasicategory is one. -/
theorem quasicategory_sHom (X Y : SSet.{u}) [Quasicategory Y] : Quasicategory (sHom X Y) :=
  inferInstanceAs (Quasicategory ((ihom X).obj Y))

/-- Extending a face by the last element gives the face of the same index. -/
theorem succLast_δ {n : ℕ} (c : Fin (n + 2)) :
    succLast (SimplexCategory.δ c) = SimplexCategory.δ c.castSucc := by
  ext i : 3
  induction i using Fin.lastCases with
  | last =>
    refine (succLast_last (SimplexCategory.δ c)).trans (Fin.ext ?_)
    change n + 2 = (c.castSucc.succAbove (Fin.last (n + 1))).val
    simp [Fin.succAbove, Fin.lt_def]
    split_ifs <;> simp
    omega
  | cast i =>
    refine (succLast_castSucc (SimplexCategory.δ c) i).trans (Fin.ext ?_)
    change (c.succAbove i).castSucc.val = (c.castSucc.succAbove i.castSucc).val
    simp [Fin.succAbove, Fin.lt_def]
    split_ifs <;> simp

/-- The face of a simplex of `LocSys(C)` is the face of the same index in the coherent nerve. -/
theorem δ_cone {n : ℕ} (c : Fin (n + 2))
    (x : (LocalSystemCat C) _⦋n + 1⦌) :
    ((LocalSystemCat C).δ c x).cone = (SimplicialNerve (Spaces C)).δ c.castSucc x.cone := by
  change (SimplicialNerve (Spaces C)).map (succLast (SimplexCategory.δ c)).op x.cone = _
  rw [succLast_δ]
  rfl

/-- The comparison edge `L ⟶ f ≫ M` in `Fun(X, C)` of an edge from `(X, L)` to `(Y, M)`: the
value at the map from the short to the long path from `0` to `2`. -/
noncomputable def comparison (y : (LocalSystemCat C) _⦋1⦌) :
    (sHom (EnrichedFunctor.obj y.cone ⟨⟨0⟩⟩)
      (EnrichedFunctor.obj y.cone ⟨⟨2⟩⟩)) _⦋1⦌ :=
  twoCell (C := Spaces C) y.cone

/-- Invertibility of an edge depends only on it with its source and target objects. -/
theorem nonempty_invStruct_of_sigma_eq {X Y X' Y' : Spaces C} {a : (sHom X Y) _⦋1⦌}
    {b : (sHom X' Y') _⦋1⦌}
    (h : (⟨X, Y, a⟩ : Σ X Y : Spaces C, (sHom X Y) _⦋1⦌) = ⟨X', Y', b⟩)
    (ha : Nonempty (Edge.mk' a).InvStruct) : Nonempty (Edge.mk' b).InvStruct := by
  cases h
  exact ha

/-- A horn of `LocSys(C)` over a simplex of spaces is a horn of one dimension higher of the
coherent nerve of simplicial sets, whose last face is the simplex of spaces. -/
theorem exists_horn {n : ℕ} (k : Fin (n + 3))
    (σ : (Λ[n + 2, k] : SSet.{u + 1}) ⟶ LocalSystemCat C)
    (τ : Δ[n + 2] ⟶ kanComplexNerve.{u})
    (w : σ ≫ proj C = Λ[n + 2, k].ι ≫ τ) :
    ∃ σ₀ : (Λ[n + 3, k.castSucc] : SSet.{u + 1}) ⟶ SimplicialNerve (Spaces C),
      (∀ (a : Fin (n + 3)) (ha : a ≠ k) (hc : a.castSucc ≠ k.castSucc),
        σ₀.app _ (horn.face k.castSucc a.castSucc hc) = (σ.app _ (horn.face k a ha)).cone) ∧
      ∀ hc : Fin.last (n + 3) ≠ k.castSucc,
        σ₀.app _ (horn.face k.castSucc (Fin.last (n + 3)) hc) =
          (inclusion C).app _ (yonedaEquiv τ) := by
  let F : ∀ j : Fin (n + 4), j ≠ k.castSucc → (SimplicialNerve (Spaces C)) _⦋n + 2⦌ :=
    Fin.lastCases (fun _ => (inclusion C).app _ (yonedaEquiv τ))
      fun a ha => (σ.app _ (horn.face k a fun h => ha (congrArg Fin.castSucc h))).cone
  have hFlast : ∀ hc, F (Fin.last (n + 3)) hc = (inclusion C).app _ (yonedaEquiv τ) := by simp [F]
  have hFcast : ∀ (a : Fin (n + 3)) (ha : a ≠ k) (hc),
      F a.castSucc hc = (σ.app _ (horn.face k a ha)).cone := by simp [F]
  let f : ∀ j : Fin (n + 4), j ≠ k.castSucc →
      ((Δ[n + 2] : SSet.{u + 1}) ⟶ SimplicialNerve (Spaces C)) :=
    fun j hj => yonedaEquiv.symm (F j hj)
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j j' hj hj' hjj'
    simp only [f, stdSimplex.δ_comp_yonedaEquiv_symm]
    refine congrArg yonedaEquiv.symm ?_
    obtain ⟨a, rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjj')
    have ha : a ≠ k := fun h => hj (congrArg Fin.castSucc h)
    rw [hFcast a ha]
    rcases Fin.eq_castSucc_or_eq_last j' with ⟨b, rfl⟩ | rfl
    · have hb : b ≠ k := fun h => hj' (congrArg Fin.castSucc h)
      have hab : a < b := Fin.castSucc_lt_castSucc_iff.1 hjj'
      rw [hFcast b hb]
      have h := congrArg yonedaEquiv
        ((horn.IsCompatible.of_hom σ).δ_pred_comp a b ha hb hab)
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_comp,
        yonedaEquiv_comp, horn.yonedaEquiv_ι, horn.yonedaEquiv_ι] at h
      have h' := congrArg Simplex.cone h
      rw [δ_cone, δ_cone] at h'
      convert h' using 2 <;> exact congrArg _ (Fin.ext (by simp))
    · rw [hFlast]
      have h₁ : (Fin.last (n + 3)).pred (Fin.ne_zero_of_lt hjj') = Fin.last (n + 2) :=
        Fin.ext (by simp)
      rw [h₁, Fin.castPred_castSucc]
      have h₂ : (σ.app _ (horn.face k a ha)).base =
          kanComplexNerve.{u}.map (SimplexCategory.δ a).op (yonedaEquiv τ) := by
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app w _) (horn.face k a ha)
        refine h.trans ?_
        conv_lhs => rw [← yonedaEquiv.symm_apply_apply τ]
        exact ι_comp_yonedaEquiv_symm_app_face k a ha _
      refine ((σ.app _ (horn.face k a ha)).δ_last_cone.trans
        (congrArg ((inclusion C).app _) h₂)).trans ?_
      exact NatTrans.naturality_apply (inclusion C) (SimplexCategory.δ a).op (yonedaEquiv τ)
  refine ⟨hf.desc, fun a ha hc => ?_, fun hc => ?_⟩
  · rw [← hFcast a ha hc, ← horn.yonedaEquiv_ι, ← yonedaEquiv_comp, hf.ι_desc]
    exact Equiv.apply_symm_apply _ _
  · rw [← hFlast hc, ← horn.yonedaEquiv_ι, ← yonedaEquiv_comp, hf.ι_desc]
    exact Equiv.apply_symm_apply _ _

/-- A coherent diagram extending the horn of a horn of `LocSys(C)` fills it. -/
theorem exists_filler {n : ℕ} (k : Fin (n + 3))
    (σ : (Λ[n + 2, k] : SSet.{u + 1}) ⟶ LocalSystemCat C)
    (τ : Δ[n + 2] ⟶ kanComplexNerve.{u})
    (X : (SimplicialNerve (Spaces C)) _⦋n + 3⦌)
    (hface : ∀ (a : Fin (n + 3)) (ha : a ≠ k),
      (SimplicialNerve (Spaces C)).δ a.castSucc X = (σ.app _ (horn.face k a ha)).cone)
    (hlast : (SimplicialNerve (Spaces C)).δ (Fin.last (n + 3)) X =
      (inclusion C).app _ (yonedaEquiv τ)) :
    ∃ l : Δ[n + 2] ⟶ LocalSystemCat C, Λ[n + 2, k].ι ≫ l = σ ∧ l ≫ proj C = τ := by
  obtain ⟨a, ha⟩ := exists_ne k
  have hC : EnrichedFunctor.obj X ⟨⟨Fin.last (n + 3)⟩⟩ = none := by
    have h := congrArg (fun y : EnrichedFunctor SSet.{u + 1} (SimplicialThickening
      (ULift.{u + 1} (Fin (n + 3)))) (Spaces C) => EnrichedFunctor.obj y ⟨⟨Fin.last (n + 2)⟩⟩)
      (hface a ha)
    change EnrichedFunctor.obj X ⟨⟨a.castSucc.succAbove (Fin.last (n + 2))⟩⟩ = _ at h
    rw [Fin.succAbove_ne_last_last (Fin.castSucc_lt_last a).ne] at h
    rw [h]
    exact (σ.app _ (horn.face k a ha)).obj_last
  let x : (LocalSystemCat C) _⦋n + 2⦌ := ⟨yonedaEquiv τ, X, hlast, hC⟩
  refine ⟨yonedaEquiv.symm x, horn.hom_ext _ _ fun j hj => ?_, yonedaEquiv.injective ?_⟩
  · refine (ι_comp_yonedaEquiv_symm_app_face (X := LocalSystemCat C) k j hj x).trans ?_
    exact Simplex.ext_cone ((δ_cone j x).trans (hface j hj))
  · rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl

/-- A horn of `LocSys(C)` with missing face opposite to a vertex other than the first has a
filler over every simplex of spaces, if this vertex is not the last one or the comparison edge
of the last edge is invertible. -/
theorem exists_lift_horn {n : ℕ} (k : Fin (n + 3)) (hk : 0 < k)
    (σ : (Λ[n + 2, k] : SSet.{u + 1}) ⟶ LocalSystemCat C)
    (τ : Δ[n + 2] ⟶ kanComplexNerve.{u})
    (w : σ ≫ proj C = Λ[n + 2, k].ι ≫ τ)
    (hedge : k = Fin.last (n + 2) → ∀ e : (Λ[n + 2, k] : SSet.{u + 1}) _⦋1⦌,
      (e.1 0).val = n + 1 → (e.1 1).val = n + 2 →
        Nonempty (Edge.mk' (comparison (σ.app _ e))).InvStruct) :
    ∃ l : Δ[n + 2] ⟶ LocalSystemCat C, Λ[n + 2, k].ι ≫ l = σ ∧ l ≫ proj C = τ := by
  obtain ⟨σ₀, h₀, h₁⟩ := exists_horn k σ τ w
  obtain ⟨obj, P, hP⟩ := exists_hornDiagram (n := n + 1) k.castSucc σ₀
  have hlk : Fin.last (n + 3) ≠ k.castSucc := (Fin.castSucc_lt_last k).ne'
  obtain ⟨a₀, ha₀⟩ := exists_ne k
  have hne : ∀ {a : Fin (n + 3)}, a ≠ k → a.castSucc ≠ k.castSucc :=
    fun h e => h (Fin.castSucc_injective _ e)
  have hobj : ∀ (c : Fin (n + 4)) (hc : c ≠ k.castSucc) (i : Fin (n + 3)),
      obj (ULift.up (c.succAbove i)) =
        EnrichedFunctor.obj (σ₀.app _ (horn.face k.castSucc c hc))
          (SimplicialThickening.mk (ULift.up i)) := fun c hc i =>
    congrArg Sigma.fst (hP c hc (ULift.up i) (ULift.up i) (op ⦋0⦌) (Chains.id (ULift.up i) _))
  have hkan : ∀ i : Fin (n + 3), KanComplex (value C (obj (ULift.up i.castSucc))) := by
    intro i
    have h := hobj _ hlk i
    rw [Fin.succAbove_last, h₁ hlk] at h
    rw [h]
    exact (Ulift.kanComplex_iff _).2 (EnrichedFunctor.obj (yonedaEquiv τ) ⟨⟨i⟩⟩).2
  have hC : Quasicategory (value C (obj (ULift.up (Fin.last (n + 3))))) := by
    have h := hobj _ (hne ha₀) (Fin.last (n + 2))
    rw [Fin.succAbove_ne_last_last (Fin.castSucc_lt_last a₀).ne, h₀ a₀ ha₀] at h
    rw [h, (σ.app _ (horn.face k a₀ ha₀)).obj_last]
    exact C.property
  let z : ULift.{u + 1} (Fin (n + 4)) := ⟨0⟩
  let t : ULift.{u + 1} (Fin (n + 4)) := ⟨Fin.last (n + 3)⟩
  have hz : ∀ x, z ≤ x := fun x => Fin.zero_le x.down
  have ht : ∀ x, x ≤ t := fun x => Fin.le_last x.down
  have hzk : z < ULift.up k.castSucc := show (0 : Fin (n + 4)) < k.castSucc from
    Fin.castSucc_pos_iff.2 hk
  have hkt : ULift.up.{u + 1} k.castSucc < t :=
    show k.castSucc < Fin.last (n + 3) from Fin.castSucc_lt_last k
  have : Quasicategory (sHom (obj z) (obj t)) := quasicategory_sHom _ _
  obtain ⟨G, hG⟩ : ∃ G : Diagram obj, G.Extends P := by
    by_cases hkl : k = Fin.last (n + 2)
    · subst hkl
      let e : ULift.{u + 1} (Fin (n + 4)) := ⟨⟨n + 1, by omega⟩⟩
      have hze : z < e := Fin.lt_def.2 (Nat.succ_pos n)
      have het : e < t := Fin.lt_def.2 (show n + 1 < n + 3 by omega)
      refine P.exists_diagram_of_invertible hz hzk hkt ht hze het
        (fun h => by simpa [e] using congrArg (fun x => x.down.val) h) fun s hs₀ hs₁ => ?_
      have hleft : Chains.cutLeft e hze.le s =
          (Chains z e).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
            ((Chains z e).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
              (Chains.cutLeft e hze.le s)) := by
        refine Chains.ext fun l => ?_
        change ((Chains.cutLeft e hze.le s).obj l).I = ((Chains.cutLeft e hze.le s).obj 0).I
        rw [Chains.cutLeft_obj, Chains.cutLeft_obj]
        ext y
        simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine or_congr_left (and_congr_left fun hye => ?_)
        have hyk : y ≠ ULift.up (Fin.last (n + 2)).castSucc := by
          rintro rfl
          have := Fin.le_def.1 hye
          simp [e] at this
        fin_cases l
        · rfl
        · exact iff_of_true (hs₁ y) ((hs₀ y).2 hyk)
      rw [P.app_congr' hleft t t hkt.ne' hkt.ne' _
        ((Chains.avoid t z e).map _ (Chains.mem_avoid_of_lt het _)),
        P.app_map _ _ _ _ t hkt.ne' (Chains.mem_avoid_of_lt het _)]
      refine nonempty_invStruct_sComp_left _ _ ?_
      have hlow : (⟨(0 : Fin (n + 4))⟩ : ULift.{u + 1} (Fin (n + 4))) ≠
          ULift.up (Fin.last (n + 2)).castSucc := hzk.ne
      have hc : (0 : Fin (n + 3)) ≠ Fin.last (n + 2) := Fin.last_pos.ne
      have hc' := hne hc
      let x : (LocalSystemCat C) _⦋n + 1⦌ := σ.app _ (horn.face (Fin.last (n + 2)) 0 hc)
      let η : ⦋1⦌ ⟶ ⦋n + 1⦌ :=
        SimplexCategory.mkOfLe ⟨n, by omega⟩ ⟨n + 1, by omega⟩ (Nat.le_succ n)
      have hx : x.cone = σ₀.app _ (horn.face _ (0 : Fin (n + 3)).castSucc hc') :=
        (h₀ 0 hc hc').symm
      have hedge' := hedge rfl ((Λ[n + 2, Fin.last (n + 2)] : SSet.{u + 1}).map η.op
        (horn.face (Fin.last (n + 2)) 0 hc)) rfl rfl
      rw [NatTrans.naturality_apply σ η.op] at hedge'
      have hval : ∀ i : Fin 3, ((succLast η).toOrderHom i).val = n + i.val := by
        intro i
        fin_cases i
        · exact congrArg Fin.val (succLast_castSucc η 0)
        · exact congrArg Fin.val (succLast_castSucc η 1)
        · exact congrArg Fin.val (succLast_last η)
      let g := (succLast η).toOrderHom.uliftMap
      let f := faceMap.{u + 1} (n + 1) (0 : Fin (n + 3)).castSucc
      have hfg : ∀ i : ULift.{u + 1} (Fin 3), (f (g i)).down.val = n + i.down.val + 1 := by
        intro i
        change ((0 : Fin (n + 4)).succAbove ((succLast η).toOrderHom i.down)).val = _
        rw [Fin.succAbove_zero, Fin.val_succ, hval]
      refine nonempty_invStruct_of_sigma_eq ?_ hedge'
      refine Eq.trans ?_ ((hP _ hc').sigma_eq (i := g ⟨0⟩) (j := g ⟨2⟩)
        (ULift.ext _ _ (Fin.ext (hfg ⟨0⟩))) (ULift.ext _ _ (Fin.ext (hfg ⟨2⟩)))
        (Chains.push g (show (Chains (ULift.up.{u + 1} (0 : Fin 3)) (ULift.up 2)).obj (op ⦋1⦌) from
          ComposableArrows.mk₁ shortToLong.{u + 1})) (Chains.cutRight e het.le s)
        (fun l => ?_) (Chains.mem_avoid_of_gt hze _)).symm
      · rw [← hx]
        rfl
      · have hl2 : l = 0 ∨ l = 1 := by
          fin_cases l
          exacts [Or.inl rfl, Or.inr rfl]
        rw [Chains.cutRight_obj, Chains.push_obj, Set.image_image]
        ext y
        simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_image]
        have hy : ∀ i : ULift.{u + 1} (Fin 3), f (g i) = y ↔ y.down.val = n + i.down.val + 1 :=
          fun i => ⟨fun h => h ▸ hfg i,
            fun h => ULift.ext _ _ (Fin.ext ((hfg i).trans h.symm))⟩
        have hs : y ∈ (s.obj l).I ↔ (y.down.val ≠ n + 2 ∨ l = 1) := by
          rcases hl2 with rfl | rfl
          · rw [hs₀]
            simp [ULift.ext_iff, Fin.ext_iff]
          · exact iff_of_true (hs₁ y) (Or.inr rfl)
        have hye : y = e ↔ y.down.val = n + 1 := by simp [e, ULift.ext_iff, Fin.ext_iff]
        rw [hs, hye, show (e ≤ y) ↔ n + 1 ≤ y.down.val from Fin.le_def]
        have := y.down.isLt
        constructor
        · intro h
          obtain ⟨i, hi, hil⟩ :
              ∃ i : Fin 3, y.down.val = n + i.val + 1 ∧ (i.val = 1 → l = 1) :=
            ⟨⟨y.down.val - (n + 1), by omega⟩, by dsimp only; omega, by
              dsimp only
              intro h1
              rcases h with ⟨h | h, -⟩ | h <;> first | exact h | omega⟩
          refine ⟨⟨i⟩, ?_, (hy ⟨i⟩).2 hi⟩
          fin_cases i
          · exact SimplicialThickening.Path.left _
          · obtain rfl := hil rfl
            exact one_mem_longPath
          · exact SimplicialThickening.Path.right _
        · rintro ⟨i, hi, hiy⟩
          rw [hy] at hiy
          rcases hl2 with rfl | rfl
          · rcases hi with rfl | rfl <;> simp at hiy <;> omega
          · omega
    · have hkn : k.val < n + 2 := Fin.val_lt_last hkl
      let e : ULift.{u + 1} (Fin (n + 4)) := ⟨(Fin.last (n + 2)).castSucc⟩
      have hze : z < e := Fin.lt_def.2 (show 0 < n + 2 by omega)
      have het : e < t := Fin.lt_def.2 (show n + 2 < n + 3 by omega)
      refine P.exists_diagram_of_invertible hz hzk hkt ht hze het
        (fun h => hkl (Fin.castSucc_injective _ (congrArg ULift.down h)).symm)
        fun s hs₀ hs₁ => ?_
      have hcov : ∀ x, e < x → t ≤ x := fun x hx => Fin.le_def.2 (by
        have := Fin.lt_def.1 hx
        simp [e, t] at this ⊢
        omega)
      have hright : Chains.cutRight e het.le s =
          (Chains e t).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
            (Chains.edge e t het.le (op ⦋0⦌)) :=
        (Chains.eq_edge het.le hcov _).trans (Chains.ext fun _ => rfl)
      rw [P.app_congr' hright z z hzk.ne hzk.ne _
        ((Chains.avoid z e t).map _ (Chains.mem_avoid_of_gt hze _)),
        P.app_map _ _ _ _ z hzk.ne (Chains.mem_avoid_of_gt hze _)]
      refine nonempty_invStruct_sComp_right _ _ ?_
      have : KanComplex (value C (obj e)) := hkan (Fin.last (n + 2))
      have : KanComplex (sHom (obj z) (obj e)) := kanComplex_sHom _ _
      exact nonempty_invStruct_of_kanComplex (Edge.mk' _)
  refine exists_filler k σ τ G.toFunctor (fun a ha => ?_) ?_
  · rw [← h₀ a ha (hne ha)]
    refine (ι_comp_yonedaEquiv_symm_app_face (X := SimplicialNerve (Spaces C)) k.castSucc _
      (hne ha) G.toFunctor).symm.trans ?_
    rw [ι_comp_yonedaEquiv_symm_toFunctor (n := n + 1) k.castSucc σ₀ P hP G hG]
  · rw [← h₁ hlk]
    refine (ι_comp_yonedaEquiv_symm_app_face (X := SimplicialNerve (Spaces C)) k.castSucc _
      hlk G.toFunctor).symm.trans ?_
    rw [ι_comp_yonedaEquiv_symm_toFunctor (n := n + 1) k.castSucc σ₀ P hP G hG]

end SSet.LocalSystemCat
