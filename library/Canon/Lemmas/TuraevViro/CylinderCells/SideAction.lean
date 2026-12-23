import Canon.Lemmas.StringNet.ActWord
import Canon.Lemmas.TuraevViro.CylinderCells.Transfer

/-!
# Morphisms on the sides of the 2-cells of a labelled manifold

Pairs of morphisms between two labels of the edges of a combinatorial 3-manifold, one pair for every
side of a 2-cell, act on the colours of the 2-cells.  The contraction of the interior 2-cells sees
only the composites of the morphisms on glued sides, and the vectors of the 3-cells see only the
composites on the two sides of an edge of a boundary sphere.

## Main definitions

* `TuraevViro.CombinatorialThreeManifold.actColour`, `actOuter`: the action on the colours of a
  2-cell, seen from the inside and from the outside of its 3-cell.

## Main results

* `TuraevViro.CombinatorialThreeManifold.dualDistrib_contractInterior_act`: the contraction depends
  on the composites on glued sides.
* `TuraevViro.CombinatorialThreeManifold.map_actColour_cellVector`: the vectors of the 3-cells
  depend on the composites on the two sides of an edge.
-/

universe w v u

namespace TuraevViro.CombinatorialThreeManifold

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

section Actions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (M : CombinatorialThreeManifold) (o : M.EdgeOrientation) (b : M.FirstSides)
  {X Y Z : M.toCellGluing.MEdge → C}

/-- The action on the word of a 2-cell is the product of the actions on its sides. -/
theorem heq_actWord {D' V' E' F' : Type} [Finite D'] (N : CombinatorialMapB D' V' E' F')
    (o' : Orientation N) (base : F' → D') (ε : E' → M.toCellGluing.MEdge)
    (δ : D' → Σ p, M.Dart p) (α : (Σ p, M.Dart p) → ∀ e, X e ⟶ Y e)
    (γ : (Σ p, M.Dart p) → ∀ e, Y e ⟶ X e) (f : F') :
    HEq (actWord N o' base (X := fun e => X (ε e)) (Y := fun e => Y (ε e))
        (fun d e => α (δ d) (ε e)) (fun d e => γ (δ d) (ε e)) f)
      (listMap (fun x : Bool × M.toCellGluing.MEdge × Σ p, M.Dart p =>
          signedMap x.1 (α x.2.2 x.2.1) (γ x.2.2 x.2.1))
        ((walk N (base f)).map fun d => (o'.1 d, ε (N.edge d), δ d))) :=
  (heq_listMap_map (fun d => (o'.1 d, ε (N.edge d), δ d))
    (g := fun x : Bool × M.toCellGluing.MEdge × Σ p, M.Dart p => signed x.1 (X x.2.1))
    (h := fun x : Bool × M.toCellGluing.MEdge × Σ p, M.Dart p => signed x.1 (Y x.2.1))
    (fun x => signedMap x.1 (α x.2.2 x.2.1) (γ x.2.2 x.2.1)) _).symm

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

/-- Pairs of morphisms between two labels of the edges, one pair for every side, act on the colours
of a 2-cell. -/
noncomputable def actColour (α : (Σ p, M.Dart p) → ∀ e, X e ⟶ Y e)
    (γ : (Σ p, M.Dart p) → ∀ e, Y e ⟶ X e) (i : Σ p, M.Face p) :
    M.faceColours o b X i →ₗ[k] M.faceColours o b Y i :=
  Linear.rightComp k (𝟙_ C) (actWord (M.sphere i.1) (o.onCell i.1) (b.1 i.1).1
    (fun d e => α ⟨i.1, d⟩ (Quot.mk _ ⟨i.1, e⟩)) (fun d e => γ ⟨i.1, d⟩ (Quot.mk _ ⟨i.1, e⟩)) i.2)

/-- Identities act trivially on the colours of a 2-cell. -/
theorem actColour_id (i : Σ p, M.Face p) :
    M.actColour o b k (fun _ e => 𝟙 (X e)) (fun _ e => 𝟙 (X e)) i = LinearMap.id :=
  LinearMap.ext fun u => (congrArg (u ≫ ·)
    (actWord_id (M.sphere i.1) (o.onCell i.1) (b.1 i.1).1 (X := M.cellLabel X i.1) i.2)).trans
      (Category.comp_id u)

/-- The action on the colours of a 2-cell uses only the morphisms on its sides. -/
theorem actColour_congr {α α' : (Σ p, M.Dart p) → ∀ e, X e ⟶ Y e}
    {γ γ' : (Σ p, M.Dart p) → ∀ e, Y e ⟶ X e} {i : Σ p, M.Face p}
    (hα : ∀ d, M.toCellGluing.faceOf d = i →
      α d (M.toCellGluing.edgeOf d) = α' d (M.toCellGluing.edgeOf d))
    (hγ : ∀ d, M.toCellGluing.faceOf d = i →
      γ d (M.toCellGluing.edgeOf d) = γ' d (M.toCellGluing.edgeOf d)) :
    M.actColour o b k α γ i = M.actColour o b k α' γ' i := by
  refine LinearMap.ext fun u => congrArg (u ≫ ·) (listMap_congr fun d hd => ?_)
  have hs : M.toCellGluing.faceOf ⟨i.1, d⟩ = i :=
    congrArg (Sigma.mk i.1) ((mem_walk_base_iff (M.sphere i.1) (b.1 i.1).2 i.2 d).1 hd)
  exact congrArg₂ (signedMap _) (hα _ hs) (hγ _ hs)

omit [Preadditive C] in
/-- Pairs of morphisms between two labels of the edges, one pair for every side, act on the colours
of a 2-cell seen from outside its 3-cell. -/
noncomputable def actOuter (α : (Σ p, M.Dart p) → ∀ e, X e ⟶ Y e)
    (γ : (Σ p, M.Dart p) → ∀ e, Y e ⟶ X e) (i : Σ p, M.Face p) (x : M.outerColours o b X i) :
    M.outerColours o b Y i :=
  x ≫ actWord (M.sphere i.1).mirror (mirrorOrientation (M.sphere i.1) (o.onCell i.1))
    (mirrorBase (M.sphere i.1) (b.1 i.1)).1 (fun d e => α ⟨i.1, d⟩ (Quot.mk _ ⟨i.1, e⟩))
    (fun d e => γ ⟨i.1, d⟩ (Quot.mk _ ⟨i.1, e⟩)) i.2

omit [Preadditive C] in
/-- Identities act trivially on the colours of a 2-cell seen from outside. -/
theorem actOuter_id (i : Σ p, M.Face p) (x : M.outerColours o b X i) :
    M.actOuter o b (fun _ e => 𝟙 (X e)) (fun _ e => 𝟙 (X e)) i x = x :=
  (congrArg (x ≫ ·) (actWord_id (M.sphere i.1).mirror (mirrorOrientation _ (o.onCell i.1))
    (mirrorBase _ (b.1 i.1)).1 (X := M.cellLabel X i.1) i.2)).trans (Category.comp_id x)

variable [PivotalCategoryB C] [IsFusion k C]

/-- The two actions are dual to each other. -/
theorem coFaceColours_actColour (α : (Σ p, M.Dart p) → ∀ e, X e ⟶ Y e)
    (γ : (Σ p, M.Dart p) → ∀ e, Y e ⟶ X e) (i : Σ p, M.Face p) (x : M.outerColours o b Y i)
    (u : M.faceColours o b X i) :
    M.coFaceColours k o b Y i.1 i.2 x (M.actColour o b k α γ i u) =
      M.coFaceColours k o b X i.1 i.2 (M.actOuter o b (fun d => γ (M.toCellGluing.flip d))
        (fun d => α (M.toCellGluing.flip d)) i x) u :=
  faceDuality_actWord (M.sphere i.1) (o.onCell i.1) (b.1 i.1) k
    (fun d e => α ⟨i.1, d⟩ (Quot.mk _ ⟨i.1, e⟩)) (fun d e => γ ⟨i.1, d⟩ (Quot.mk _ ⟨i.1, e⟩)) i.2
    x u

omit [Preadditive C] [PivotalCategoryB C] [IsFusion k C] in
/-- The action on an interior 2-cell from its other side. -/
theorem heq_actWord_partner (α : (Σ p, M.Dart p) → ∀ e, X e ⟶ Y e)
    (γ : (Σ p, M.Dart p) → ∀ e, Y e ⟶ X e) {i : Σ p, M.Face p} (h : M.partner b i ≠ i) :
    HEq (actWord (M.sphere (M.partner b i).1) (o.onCell _) (b.1 _).1
        (fun d e => α ⟨_, d⟩ (Quot.mk _ ⟨(M.partner b i).1, e⟩))
        (fun d e => γ ⟨_, d⟩ (Quot.mk _ ⟨(M.partner b i).1, e⟩)) (M.partner b i).2)
      (actWord (M.sphere i.1).mirror (mirrorOrientation (M.sphere i.1) (o.onCell i.1))
        (mirrorBase (M.sphere i.1) (b.1 i.1)).1
        (fun d e => α (M.glue (M.toCellGluing.flip ⟨i.1, d⟩)) (Quot.mk _ ⟨i.1, e⟩))
        (fun d e => γ (M.glue (M.toCellGluing.flip ⟨i.1, d⟩)) (Quot.mk _ ⟨i.1, e⟩)) i.2) := by
  have hw : (walk (M.sphere (M.partner b i).1) ((b.1 _).1 (M.partner b i).2)).map
        (fun d => ((o.onCell (M.partner b i).1).1 d, M.toCellGluing.edgeOf ⟨(M.partner b i).1, d⟩,
          (⟨(M.partner b i).1, d⟩ : Σ p, M.Dart p))) =
      (walk (M.sphere i.1).mirror ((mirrorBase (M.sphere i.1) (b.1 i.1)).1 i.2)).map
        (fun d => ((mirrorOrientation (M.sphere i.1) (o.onCell i.1)).1 d,
          M.toCellGluing.edgeOf ⟨i.1, d⟩, M.glue (M.toCellGluing.flip ⟨i.1, d⟩))) := by
    have h₁ : (M.sides b (M.partner b i)).map (fun d => (o.1 d, M.toCellGluing.edgeOf d, d)) =
        (walk (M.sphere (M.partner b i).1) ((b.1 _).1 (M.partner b i).2)).map
          (fun d => ((o.onCell (M.partner b i).1).1 d,
            M.toCellGluing.edgeOf ⟨(M.partner b i).1, d⟩,
              (⟨(M.partner b i).1, d⟩ : Σ p, M.Dart p))) := by
      rw [M.sides_eq_map_walk, List.map_map]
      rfl
    rw [← h₁, M.sides_partner b h]
    change _ = (walk (M.sphere i.1).mirror ((M.sphere i.1).rot _)).map _
    rw [walk_mirror_rot (M.sphere i.1) (M' := (M.sphere i.1).mirror) rfl rfl, List.map_map,
      List.map_map]
    have hd : ∀ d ∈ (M.sides b i).reverse,
        ((fun d => (o.1 d, M.toCellGluing.edgeOf d, d)) ∘ M.glue) d =
          (!o.1 d, M.toCellGluing.edgeOf d, M.glue d) := fun d hd => by
      have hd' := M.isInterior_of_mem_sides b h (List.mem_reverse.1 hd)
      exact Prod.ext (o.2.2 d hd') (Prod.ext (M.edgeOf_glue hd') rfl)
    rw [List.map_congr_left hd, M.sides_eq_map_walk, ← List.map_reverse, List.map_map]
    exact congrArg (fun g => List.map g _) (funext fun d =>
      (Prod.ext (o.2.1 ⟨i.1, d⟩) (Prod.ext (M.edgeOf_flip ⟨i.1, d⟩)
        (congrArg (fun d => M.glue ⟨i.1, d⟩) ((M.sphere i.1).flip_flip d)))).symm)
  exact (M.heq_actWord _ _ _ (fun e => Quot.mk _ ⟨(M.partner b i).1, e⟩) (Sigma.mk _) α γ _).trans
    ((congr_arg_heq _ hw).trans (M.heq_actWord (M.sphere i.1).mirror
      (mirrorOrientation (M.sphere i.1) (o.onCell i.1)) (mirrorBase (M.sphere i.1) (b.1 i.1)).1
      (fun e => Quot.mk _ ⟨i.1, e⟩) (fun d => M.glue (M.toCellGluing.flip ⟨i.1, d⟩)) α γ i.2).symm)

/-- **The evaluation of an interior 2-cell after actions on its two sides** is the evaluation after
the composites of the actions on glued sides. -/
theorem sidePairing_actColour (α : (Σ p, M.Dart p) → ∀ e, X e ⟶ Y e)
    (γ : (Σ p, M.Dart p) → ∀ e, Y e ⟶ X e) (i : Σ p, M.Face p) (h : M.partner b i ≠ i)
    (u : M.faceColours o b X i) (v : M.faceColours o b X (M.partner b i)) :
    M.sidePairing o b Y k i h (M.actColour o b k α γ i u) (M.actColour o b k α γ _ v) =
      M.coFaceColours k o b X i.1 i.2 (M.actOuter o b
        (fun d e => α (M.glue (M.toCellGluing.flip d)) e ≫ γ (M.toCellGluing.flip d) e)
        (fun d e => α (M.toCellGluing.flip d) e ≫ γ (M.glue (M.toCellGluing.flip d)) e) i
        (v ≫ eqToHom (M.partnerWord_eq o b X h))) u := by
  have key : ∀ {A B A' B' : C} (hA : A = A') (hB : B = B') {T : A ⟶ B} {T' : A' ⟶ B'}
      (_ : HEq T T') (x : 𝟙_ C ⟶ A), (x ≫ T) ≫ eqToHom hB = (x ≫ eqToHom hA) ≫ T' := by
    rintro A B _ _ rfl rfl T T' hT x
    rw [eq_of_heq hT, eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id]
  have h₁ := key (M.partnerWord_eq o b X h) (M.partnerWord_eq o b Y h)
    (M.heq_actWord_partner o b α γ h) v
  refine Eq.trans (congrArg (fun y => M.coFaceColours k o b Y i.1 i.2 y
    (M.actColour o b k α γ i u)) h₁) ?_
  rw [M.coFaceColours_actColour]
  refine congrArg (fun y => M.coFaceColours k o b X i.1 i.2 y u) ?_
  exact (Category.assoc _ _ _).trans (congrArg _ (actWord_comp _ _ _ _ _ _ _ _))

omit [Preadditive C] [PivotalCategoryB C] [IsFusion k C] in
/-- The action on the colours of a 2-cell seen from outside uses only the morphisms on its sides. -/
theorem actOuter_flip_congr {α α' : (Σ p, M.Dart p) → ∀ e, X e ⟶ Y e}
    {γ γ' : (Σ p, M.Dart p) → ∀ e, Y e ⟶ X e} {i : Σ p, M.Face p}
    (hα : ∀ d ∈ M.sides b i, α d (M.toCellGluing.edgeOf d) = α' d (M.toCellGluing.edgeOf d))
    (hγ : ∀ d ∈ M.sides b i, γ d (M.toCellGluing.edgeOf d) = γ' d (M.toCellGluing.edgeOf d))
    (x : M.outerColours o b X i) :
    M.actOuter o b (fun d => α (M.toCellGluing.flip d)) (fun d => γ (M.toCellGluing.flip d)) i x =
      M.actOuter o b (fun d => α' (M.toCellGluing.flip d)) (fun d => γ' (M.toCellGluing.flip d)) i
        x := by
  refine congrArg (x ≫ ·) (listMap_congr fun d hd => ?_)
  have hs : M.toCellGluing.flip ⟨i.1, d⟩ ∈ M.sides b i := by
    change d ∈ walk (M.sphere i.1).mirror ((M.sphere i.1).rot _) at hd
    rw [walk_mirror_rot (M.sphere i.1) (M' := (M.sphere i.1).mirror) rfl rfl, List.mem_map] at hd
    obtain ⟨y, hy, rfl⟩ := hd
    rw [M.sides_eq_map_walk]
    refine List.mem_map.2 ⟨y, List.mem_reverse.1 hy, ?_⟩
    exact congrArg (Sigma.mk i.1) ((M.sphere i.1).flip_flip y).symm
  have h₁ := hα _ hs
  have h₂ := hγ _ hs
  rw [M.edgeOf_flip] at h₁ h₂
  exact congrArg₂ (signedMap _) h₁ h₂

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **The contraction of the interior 2-cells sees only the composites of the actions on glued
sides.** -/
theorem dualDistrib_contractInterior_act {α : (Σ p, M.Dart p) → ∀ e, X e ⟶ Y e}
    {γ : (Σ p, M.Dart p) → ∀ e, Y e ⟶ X e} {α' : (Σ p, M.Dart p) → ∀ e, X e ⟶ Z e}
    {γ' : (Σ p, M.Dart p) → ∀ e, Z e ⟶ X e}
    (h : ∀ d, M.toCellGluing.IsInterior d →
      α d (M.toCellGluing.edgeOf d) ≫ γ (M.glue d) (M.toCellGluing.edgeOf d) =
        α' d (M.toCellGluing.edgeOf d) ≫ γ' (M.glue d) (M.toCellGluing.edgeOf d))
    {ψ : ∀ t : M.BoundaryFace, M.outerColours o b Y t.1}
    {ψ' : ∀ t : M.BoundaryFace, M.outerColours o b Z t.1}
    (hψ : ∀ t, M.actOuter o b (fun d => γ (M.toCellGluing.flip d))
        (fun d => α (M.toCellGluing.flip d)) t.1 (ψ t) =
      M.actOuter o b (fun d => γ' (M.toCellGluing.flip d))
        (fun d => α' (M.toCellGluing.flip d)) t.1 (ψ' t))
    (z : ⨂[k] i : Σ p, M.Face p, M.faceColours o b X i) :
    PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b Y t.1.1 t.1.2 (ψ t))
        (M.contractInterior b k o Y (PiTensorProduct.map (M.actColour o b k α γ) z)) =
      PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b Z t.1.1 t.1.2 (ψ' t))
        (M.contractInterior b k o Z (PiTensorProduct.map (M.actColour o b k α' γ') z)) := by
  have := Fintype.ofFinite M.BoundaryFace
  obtain ⟨S⟩ := M.nonempty_sideChoice b
  have h' : ∀ d, M.toCellGluing.IsInterior d →
      α (M.glue d) (M.toCellGluing.edgeOf d) ≫ γ d (M.toCellGluing.edgeOf d) =
        α' (M.glue d) (M.toCellGluing.edgeOf d) ≫ γ' d (M.toCellGluing.edgeOf d) := fun d hd => by
    have hg := h (M.glue d) (by rw [CellGluing.IsInterior, M.glue_glue]; exact Ne.symm hd)
    rwa [M.glue_glue, M.edgeOf_glue hd] at hg
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r u =>
    simp only [map_smul, PiTensorProduct.map_tprod]
    rw [M.contractInterior_tprod b k o Y S, M.contractInterior_tprod b k o Z S, map_smul, map_smul,
      PiTensorProduct.dualDistrib_apply, PiTensorProduct.dualDistrib_apply]
    refine congrArg _ (congrArg₂ _ (finprod_congr fun s => ?_)
      (Finset.prod_congr rfl fun t _ => ?_))
    · rw [M.sidePairing_actColour, M.sidePairing_actColour]
      exact congrArg (fun y => M.coFaceColours k o b X _ _ y (u s.1)) (M.actOuter_flip_congr o b
        (α := fun d e => α (M.glue d) e ≫ γ d e) (α' := fun d e => α' (M.glue d) e ≫ γ' d e)
        (γ := fun d e => α d e ≫ γ (M.glue d) e) (γ' := fun d e => α' d e ≫ γ' (M.glue d) e)
        (fun d hd => h' d (M.isInterior_of_mem_sides b (S.partner_ne _ s.2) hd))
        (fun d hd => h d (M.isInterior_of_mem_sides b (S.partner_ne _ s.2) hd)) _)
    · rw [M.coFaceColours_actColour, M.coFaceColours_actColour, hψ]
  | add z z' hz hz' => simp only [map_add, hz, hz']

end Actions

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (M : CombinatorialThreeManifold) (o : M.EdgeOrientation) (b : M.FirstSides)
  {X Y Z : M.toCellGluing.MEdge → C}

/-- **The vectors of the 3-cells see only the composites of the actions on the two sides of an edge
of a boundary sphere.** -/
theorem map_actColour_cellVector [Fintype M.Cell]
    [∀ i, FiniteDimensional k (M.faceColours o b X i)]
    [∀ i, FiniteDimensional k (M.faceColours o b Y i)] {α : (Σ p, M.Dart p) → ∀ e, X e ⟶ Z e}
    {γ : (Σ p, M.Dart p) → ∀ e, Z e ⟶ X e} {α' : (Σ p, M.Dart p) → ∀ e, Y e ⟶ Z e}
    {γ' : (Σ p, M.Dart p) → ∀ e, Z e ⟶ Y e}
    (h : ∀ d, γ d (M.toCellGluing.edgeOf d) ≫
        α (M.toCellGluing.flip d) (M.toCellGluing.edgeOf d) =
      γ' d (M.toCellGluing.edgeOf d) ≫
        α' (M.toCellGluing.flip d) (M.toCellGluing.edgeOf d)) :
    PiTensorProduct.map (M.actColour o b k α γ)
        (PiTensorProduct.sigmaProd (V := fun i => M.faceColours o b X i)
          fun p => M.cellVector k o b X p) =
      PiTensorProduct.map (M.actColour o b k α' γ')
        (PiTensorProduct.sigmaProd (V := fun i => M.faceColours o b Y i)
          fun p => M.cellVector k o b Y p) := by
  have := fun i : Σ p, M.Face p => IsLocallyFinite.finite_hom (k := k) (𝟙_ C)
    (boundaryWord (M.sphere i.1) (o.onCell i.1) (b.1 i.1).1 (M.cellLabel Z i.1) i.2)
  have := Fintype.ofFinite (Σ p, M.Face p)
  refine PiTensorProduct.ext_of_pairing fun φ => ?_
  let χ : ∀ i, M.outerColours o b Z i := fun i => (M.coFaceColours k o b Z i.1 i.2).symm (φ i)
  have hφ : φ = fun i => M.coFaceColours k o b Z i.1 i.2 (χ i) :=
    funext fun i => (LinearEquiv.apply_symm_apply _ _).symm
  have key : ∀ {W : M.toCellGluing.MEdge → C} [∀ i, FiniteDimensional k (M.faceColours o b W i)]
      (α : (Σ p, M.Dart p) → ∀ e, W e ⟶ Z e) (γ : (Σ p, M.Dart p) → ∀ e, Z e ⟶ W e),
      PiTensorProduct.dualDistrib (⨂ₜ[k] i, φ i) (PiTensorProduct.map (M.actColour o b k α γ)
          (PiTensorProduct.sigmaProd (V := fun i => M.faceColours o b W i)
            fun p => M.cellVector k o b W p)) =
        ∏ p, graphEvaluation k (M.sphere p).mirror (M.hasGenus_sphere p).mirror
          (mirrorOrientation (M.sphere p) (o.onCell p)) (mirrorBase (M.sphere p) (b.1 p))
          (M.cellLabel W p) fun f => M.actOuter o b (fun d => γ (M.toCellGluing.flip d))
            (fun d => α (M.toCellGluing.flip d)) ⟨p, f⟩ (χ ⟨p, f⟩) := by
    intro W _ α γ
    have hφ' : (fun i => (φ i).comp (M.actColour o b k α γ i)) = fun i =>
        M.coFaceColours k o b W i.1 i.2 (M.actOuter o b (fun d => γ (M.toCellGluing.flip d))
          (fun d => α (M.toCellGluing.flip d)) i (χ i)) := funext fun i => LinearMap.ext fun u => by
      rw [hφ]
      exact M.coFaceColours_actColour o b k α γ i (χ i) u
    rw [PiTensorProduct.dualDistrib_map, hφ']
    refine (PiTensorProduct.dualDistrib_sigmaProd _ _).trans
      (Finset.prod_congr rfl fun p _ => M.cellVector_pairing k o b W p _)
  rw [key, key]
  refine Finset.prod_congr rfl fun p _ => ?_
  refine graphEvaluation_actWord k (M.sphere p).mirror (M.hasGenus_sphere p).mirror
    (mirrorOrientation (M.sphere p) (o.onCell p)) (mirrorBase (M.sphere p) (b.1 p))
    (X := M.cellLabel Z p) (Y := M.cellLabel X p) (Z := M.cellLabel Y p)
    (α := fun d e => γ (M.toCellGluing.flip ⟨p, d⟩) (Quot.mk _ ⟨p, e⟩))
    (γ := fun d e => α (M.toCellGluing.flip ⟨p, d⟩) (Quot.mk _ ⟨p, e⟩))
    (α' := fun d e => γ' (M.toCellGluing.flip ⟨p, d⟩) (Quot.mk _ ⟨p, e⟩))
    (γ' := fun d e => α' (M.toCellGluing.flip ⟨p, d⟩) (Quot.mk _ ⟨p, e⟩)) (fun d => ?_)
    fun f => χ ⟨p, f⟩
  have h' := h (M.toCellGluing.flip ⟨p, d⟩)
  rw [M.edgeOf_flip] at h'
  exact h'

end TuraevViro.CombinatorialThreeManifold
