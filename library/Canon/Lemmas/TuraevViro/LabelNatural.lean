import Canon.Lemmas.StringNet.LabelNatural
import Canon.Lemmas.TuraevViro.UnitLabelling

/-!
# Equivalent labellings have corresponding invariants

Isomorphisms of the labels of the edges carry the local invariants and the vector of a manifold to
those of the other labelling, so a representative may be taken from every class of labellings.

## Main results

* `TuraevViro.CombinatorialThreeManifold.labelledInvariant_iso`.
-/

universe w v u

namespace TuraevViro.CombinatorialThreeManifold

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

section Pairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (M : CombinatorialThreeManifold) (o : M.EdgeOrientation) (b : M.FirstSides)
  {X Y : M.toCellGluing.MEdge → C} (e : ∀ i, X i ≅ Y i)

/-- The product over a walk of the maps of the labels depends on the directed edges alone. -/
theorem heq_wordMap {D' V' E' F' : Type} [Finite D'] (N : CombinatorialMapB D' V' E' F')
    (o' : Orientation N) (base : F' → D') (ι : E' → M.toCellGluing.MEdge) (f : F') :
    HEq (wordMap N o' base (fun x => e (ι x)) f)
      (listMap (fun x : Bool × M.toCellGluing.MEdge => signedMap x.1 (e x.2).hom (e x.2).inv)
        ((walk N (base f)).map fun d => (o'.1 d, ι (N.edge d)))) :=
  (heq_listMap_map (fun d => (o'.1 d, ι (N.edge d)))
    (g := fun x : Bool × M.toCellGluing.MEdge => signed x.1 (X x.2))
    (h := fun x : Bool × M.toCellGluing.MEdge => signed x.1 (Y x.2))
    (fun x => signedMap x.1 (e x.2).hom (e x.2).inv) _).symm

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

/-- Isomorphisms of the labels act on the colours of a 2-cell. -/
noncomputable def colourMap (i : Σ p, M.Face p) :
    M.faceColours o b X i →ₗ[k] M.faceColours o b Y i :=
  Linear.rightComp k (𝟙_ C)
    (wordMap (M.sphere i.1) (o.onCell i.1) (b.1 i.1).1
      (fun x => e (Quot.mk _ ⟨i.1, x⟩)) i.2)

variable [PivotalCategoryB C] [IsFusion k C]

/-- Isomorphisms of the labels keep the evaluation of an interior 2-cell. -/
theorem sidePairing_colourMap (i : Σ p, M.Face p) (h : M.partner b i ≠ i)
    (ψ : M.faceColours o b X i) (φ : M.faceColours o b X (M.partner b i)) :
    M.sidePairing o b Y k i h (M.colourMap o b e k i ψ) (M.colourMap o b e k _ φ) =
      M.sidePairing o b X k i h ψ φ := by
  have hw : (walk (M.sphere (M.partner b i).1) ((b.1 _).1 (M.partner b i).2)).map
        (fun d => ((o.onCell (M.partner b i).1).1 d,
          M.toCellGluing.edgeOf ⟨(M.partner b i).1, d⟩)) =
      (walk (M.sphere i.1).mirror ((mirrorBase (M.sphere i.1) (b.1 i.1)).1 i.2)).map
        (fun d => ((mirrorOrientation (M.sphere i.1) (o.onCell i.1)).1 d,
          M.toCellGluing.edgeOf ⟨i.1, d⟩)) := by
    have h₁ : (M.sides b (M.partner b i)).map (fun d => (o.1 d, M.toCellGluing.edgeOf d)) =
        (walk (M.sphere (M.partner b i).1) ((b.1 _).1 (M.partner b i).2)).map
          (fun d => ((o.onCell (M.partner b i).1).1 d,
            M.toCellGluing.edgeOf ⟨(M.partner b i).1, d⟩)) := by
      rw [M.sides_eq_map_walk, List.map_map]
      rfl
    rw [← h₁, M.sides_partner b h]
    change _ = (walk (M.sphere i.1).mirror ((M.sphere i.1).rot _)).map _
    rw [walk_mirror_rot (M.sphere i.1) (M' := (M.sphere i.1).mirror) rfl rfl, List.map_map,
      List.map_map]
    have hd : ∀ d ∈ (M.sides b i).reverse,
        ((fun d => (o.1 d, M.toCellGluing.edgeOf d)) ∘ M.glue) d =
          (!o.1 d, M.toCellGluing.edgeOf d) := fun d hd => by
      have hd' := M.isInterior_of_mem_sides b h (List.mem_reverse.1 hd)
      exact Prod.ext (o.2.2 d hd') (M.edgeOf_glue hd')
    rw [List.map_congr_left hd, M.sides_eq_map_walk, ← List.map_reverse, List.map_map]
    exact congrArg (fun g => List.map g _) (funext fun d =>
      (Prod.ext (o.2.1 ⟨i.1, d⟩) (M.edgeOf_flip ⟨i.1, d⟩)).symm)
  have hT : HEq (wordMap (M.sphere (M.partner b i).1) (o.onCell _) (b.1 _).1
        (fun x => e (Quot.mk _ ⟨(M.partner b i).1, x⟩)) (M.partner b i).2)
      (wordMap (M.sphere i.1).mirror (mirrorOrientation (M.sphere i.1) (o.onCell i.1))
        (mirrorBase (M.sphere i.1) (b.1 i.1)).1 (fun x => e (Quot.mk _ ⟨i.1, x⟩)) i.2) :=
    (M.heq_wordMap e _ _ _ (fun x => Quot.mk _ ⟨(M.partner b i).1, x⟩) _).trans
      ((congr_arg_heq _ hw).trans (M.heq_wordMap e (M.sphere i.1).mirror
        (mirrorOrientation (M.sphere i.1) (o.onCell i.1)) (mirrorBase (M.sphere i.1) (b.1 i.1)).1
        (fun x => Quot.mk _ ⟨i.1, x⟩) i.2).symm)
  have key : ∀ {A B A' B' : C} (hA : A = A') (hB : B = B') {T : A ⟶ B} {T' : A' ⟶ B'}
      (_ : HEq T T') (x : 𝟙_ C ⟶ A), (x ≫ T) ≫ eqToHom hB = (x ≫ eqToHom hA) ≫ T' := by
    rintro A B _ _ rfl rfl T T' hT x
    rw [eq_of_heq hT, eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id]
  refine Eq.trans ?_ (faceDuality_wordMap (M.sphere i.1) (o.onCell i.1) k (b.1 i.1)
    (fun x => e (Quot.mk _ ⟨i.1, x⟩)) i.2 (φ ≫ eqToHom (M.partnerWord_eq o b X h)) ψ)
  exact congrArg (fun y => faceDuality (M.sphere i.1) (o.onCell i.1) k (M.cellLabel Y i.1)
    (b.1 i.1) i.2 y (M.colourMap o b e k i ψ))
    (key (M.partnerWord_eq o b X h) (M.partnerWord_eq o b Y h) hT φ)

end Pairing

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (M : CombinatorialThreeManifold) (o : M.EdgeOrientation) (b : M.FirstSides)
  {X Y : M.toCellGluing.MEdge → C} (e : ∀ i, X i ≅ Y i)

/-- Equivalent labellings have corresponding local invariants. -/
theorem cellVector_iso (p : M.Cell) :
    PiTensorProduct.map (fun f => M.colourMap o b e k ⟨p, f⟩) (M.cellVector k o b X p) =
      M.cellVector k o b Y p := by
  have := fun f : M.Face p => IsLocallyFinite.finite_hom (k := k) (𝟙_ C)
    (boundaryWord (M.sphere p) (o.onCell p) (b.1 p).1 (M.cellLabel Y p) f)
  have := Fintype.ofFinite (M.Face p)
  refine PiTensorProduct.ext_of_pairing fun ξ => ?_
  let Tm := fun f : M.Face p => wordMap (M.sphere p).mirror
    (mirrorOrientation (M.sphere p) (o.onCell p)) (mirrorBase (M.sphere p) (b.1 p)).1
    (fun x => e (Quot.mk _ ⟨p, x⟩)) f
  have hT : ∀ f, IsIso (Tm f) := fun f => isIso_listMap _ (fun d => by
    rcases (mirrorOrientation (M.sphere p) (o.onCell p)).1 d
    · change IsIso (rightAdjointMate _)
      exact ⟨rightAdjointMate (e (Quot.mk _ ⟨p, (M.sphere p).mirror.edge d⟩)).hom,
        by rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id],
        by rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]⟩
    · change IsIso (e _).hom
      infer_instance) _
  let χ := fun f => (M.coFaceColours k o b Y p f).symm (ξ f) ≫ @inv _ _ _ _ (Tm f) (hT f)
  have hχ : ∀ f, χ f ≫ Tm f = (M.coFaceColours k o b Y p f).symm (ξ f) := fun f => by
    have := hT f
    exact (Category.assoc _ _ _).trans
      ((congrArg _ (IsIso.inv_hom_id (Tm f))).trans (Category.comp_id _))
  have hξ : (fun f => (ξ f).comp (M.colourMap o b e k ⟨p, f⟩)) =
      fun f => M.coFaceColours k o b X p f (χ f) := funext fun f => LinearMap.ext fun ψ => by
    have h := faceDuality_wordMap (M.sphere p) (o.onCell p) k (b.1 p)
      (fun x => e (Quot.mk _ ⟨p, x⟩)) f (χ f) ψ
    rw [hχ] at h
    refine Eq.trans ?_ h
    change ξ f _ = M.coFaceColours k o b Y p f _ _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [PiTensorProduct.dualDistrib_map, hξ]
  refine (M.cellVector_pairing k o b X p χ).trans ?_
  refine (graphEvaluation_wordMap k (M.sphere p).mirror (M.hasGenus_sphere p).mirror _ _
    (fun x => e (Quot.mk _ ⟨p, x⟩)) χ).symm.trans ?_
  refine Eq.trans ?_ ((M.cellVector_pairing k o b Y p
    (fun f => (M.coFaceColours k o b Y p f).symm (ξ f))).symm.trans ?_)
  · exact congrArg _ (funext hχ)
  · simp

/-- **Equivalent labellings have corresponding invariants.** -/
theorem labelledInvariant_iso :
    PiTensorProduct.map (fun t : M.BoundaryFace => M.colourMap o b e k t.1)
        (M.labelledInvariant k o b X) =
      M.labelledInvariant k o b Y := by
  have := fun i : Σ p, M.Face p => IsLocallyFinite.finite_hom (k := k) (𝟙_ C)
    (boundaryWord (M.sphere i.1) (o.onCell i.1) (b.1 i.1).1 (M.cellLabel X i.1) i.2)
  have := fun i : Σ p, M.Face p => IsLocallyFinite.finite_hom (k := k) (𝟙_ C)
    (boundaryWord (M.sphere i.1) (o.onCell i.1) (b.1 i.1).1 (M.cellLabel Y i.1) i.2)
  let _ : Fintype M.Cell := Fintype.ofFinite M.Cell
  obtain ⟨S⟩ := M.nonempty_sideChoice b
  have hc : ∀ x : ⨂[k] i : Σ p, M.Face p, M.faceColours o b X i,
      M.contractInterior b k o Y (PiTensorProduct.map (fun i => M.colourMap o b e k i) x) =
        PiTensorProduct.map (fun t : M.BoundaryFace => M.colourMap o b e k t.1)
          (M.contractInterior b k o X x) := by
    intro x
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r u =>
      rw [map_smul, map_smul, map_smul, map_smul, PiTensorProduct.map_tprod,
        M.contractInterior_tprod b k o _ S, M.contractInterior_tprod b k o _ S, map_smul,
        PiTensorProduct.map_tprod]
      exact congrArg (r • ·) (congrArg₂ _ (finprod_congr fun s =>
        M.sidePairing_colourMap o b e k s.1 _ _ _) rfl)
    | add x y hx hy => simp only [map_add, hx, hy]
  have hs : PiTensorProduct.map (fun i => M.colourMap o b e k i)
        (PiTensorProduct.sigmaProd (V := fun i => M.faceColours o b X i)
          fun p => M.cellVector k o b X p) =
      PiTensorProduct.sigmaProd (V := fun i => M.faceColours o b Y i)
        fun p => M.cellVector k o b Y p := by
    simp only [← cellVector_iso k M o b e]
    exact PiTensorProduct.map_sigmaProd _ _
  unfold labelledInvariant
  rw [← hs, hc]

end TuraevViro.CombinatorialThreeManifold
