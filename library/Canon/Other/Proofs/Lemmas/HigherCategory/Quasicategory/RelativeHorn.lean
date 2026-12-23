import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.InvertibleHomotopy

/-!
# Relative horns in directions of equivalences

Against an inner fibration of quasicategories which lifts horns of index `0` with invertible first
edge, a map on the union of `A × Δ^{n+1}` and `B × Λ^{n+1}_i`, with `A` containing all vertices,
lifts over any map on `B × Δ^{n+1}` for every index `i`, as soon as it carries the edges constant
in `B` into equivalences; the lift does the same.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {S S' B C : SSet.{u}} {n : ℕ}

/-- A map on a part of a product carries the edges constant in the first factor into
equivalences. -/
def IsVerticallyInvertible {X : SSet.{u}} {D : (B ⊗ X).Subcomplex}
    (f : (D : SSet.{u}) ⟶ S) : Prop :=
  ∀ (b : B _⦋0⦌) (e : X _⦋1⦌) (h : (B.σ 0 b, e) ∈ D.obj _),
    IsEquivalenceEdge_o (Edge.mk' (f.app _ ⟨_, h⟩))

variable (A : B.Subcomplex) {i : Fin (n + 2)}
  (P : (Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n + 1])

/-- A deformation of a simplex, applied to a product with it. -/
noncomputable def deformation :
    (Δ[1] : SSet.{u}) ⊗ (B ⊗ (Δ[n + 1] : SSet.{u})) ⟶ B ⊗ (Δ[n + 1] : SSet.{u}) :=
  lift (snd _ _ ≫ fst _ _) (lift (snd _ _ ≫ snd _ _) (fst _ _) ≫ P)

/-- A deformation of a simplex preserving a horn, applied to a relative horn. -/
noncomputable def deformedCylinder
    (hP : ∀ (m : SimplexCategoryᵒᵖ) x t, x ∈ Λ[n + 1, i].obj m →
      P.app m (x, t) ∈ Λ[n + 1, i].obj m) :
    (Δ[1] : SSet.{u}) ⊗ (A.unionProd Λ[n + 1, i] : SSet.{u}) ⟶
      (A.unionProd Λ[n + 1, i] : SSet.{u}) :=
  Subcomplex.lift ((Δ[1] : SSet.{u}) ◁ (A.unionProd Λ[n + 1, i]).ι ≫ deformation P) (by
    rintro m - ⟨⟨t, ⟨⟨b, x⟩, hz⟩⟩, rfl⟩
    rcases hz with ⟨-, hx⟩ | ⟨hb, -⟩
    · exact Or.inl ⟨trivial, hP m x t hx⟩
    · exact Or.inr ⟨hb, trivial⟩)

variable {A P}

/-- A deformation of a vertically invertible map is pointwise invertible. -/
theorem isPointwiseInvertible_deformedCylinder
    {f : (A.unionProd Λ[n + 1, i] : SSet.{u}) ⟶ S} (hf : IsVerticallyInvertible f) (hP) :
    IsPointwiseInvertible (deformedCylinder A P hP ≫ f) := fun c ↦
  hf _ _ ((deformedCylinder A P hP).app _
    (stdSimplex.objEquiv.symm (𝟙 _), (A.unionProd Λ[n + 1, i] : SSet.{u}).σ 0 c)).2

/-- An edge constant in a point under a pointwise invertible homotopy is an equivalence. -/
theorem IsPointwiseInvertible.isEquivalenceEdge_app {h : Δ[1] ⊗ C ⟶ S}
    (hh : IsPointwiseInvertible h) (t : (Δ[1] : SSet.{u}) _⦋1⦌) (c : C _⦋0⦌) :
    IsEquivalenceEdge_o (Edge.mk' (h.app _ (t, C.σ 0 c))) := by
  by_cases ht : t 0 = t 1
  · have : t = (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm (t 0)) := by
      apply stdSimplex.objEquiv.injective
      ext k
      fin_cases k
      · rfl
      · exact congrArg Fin.val ht.symm
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_
      (isEquivalenceEdge_σ (h.app _ (stdSimplex.obj₀Equiv.symm (t 0), c)))
    exact (NatTrans.naturality_apply h _ _).symm.trans
      (congrArg (fun u ↦ h.app _ (u, C.σ 0 c)) this.symm)
  · have : t = stdSimplex.objEquiv.symm (𝟙 _) := by
      have hm : t 0 ≤ t 1 := (stdSimplex.asOrderHom t).monotone (Fin.zero_le _)
      have ht' : t 0 < t 1 := lt_of_le_of_ne hm ht
      apply stdSimplex.objEquiv.injective
      ext k
      have h₀ : (t 0 : ℕ) < (t 1 : ℕ) := ht'
      have h₁ : (t 1 : ℕ) < 2 := (t 1).isLt
      fin_cases k
      · change (t 0 : ℕ) = 0; omega
      · change (t 1 : ℕ) = 1; omega
    exact this ▸ hh c

/-- Deforming towards the horn of index `0` preserves it. -/
theorem hornPull_mem (n : ℕ) (m : SimplexCategoryᵒᵖ) (x : (Δ[n + 1] : SSet.{u}).obj m)
    (t : (Δ[1] : SSet.{u}).obj m) (hx : x ∈ Λ[n + 1, 0].obj m) :
    (hornPull n).app m (x, t) ∈ Λ[n + 1, 0].obj m := by
  obtain ⟨c, hc, h⟩ := exists_missing_of_mem_horn hx
  refine mem_horn_of_missing _ c hc fun k ↦ ?_
  change (if _ then 0 else stdSimplex.asOrderHom x k) ≠ c
  split_ifs
  exacts [hc.symm, h k]

/-- Deforming towards a horn of positive index preserves it. -/
theorem hornPush_mem (m : SimplexCategoryᵒᵖ) (x : (Δ[n + 1] : SSet.{u}).obj m)
    (t : (Δ[1] : SSet.{u}).obj m) (hx : x ∈ Λ[n + 1, i].obj m) :
    (hornPush i).app m (x, t) ∈ Λ[n + 1, i].obj m := by
  obtain ⟨c, hc, h⟩ := exists_missing_of_mem_horn hx
  refine mem_horn_of_missing _ c hc fun k ↦ ?_
  change (if _ then i else stdSimplex.asOrderHom x k) ≠ c
  split_ifs
  exacts [hc.symm, h k]

/-- Deforming towards the horn of index `0` ends at the identity. -/
theorem atTime_one_deformation_hornPull :
    atTime 1 (B ⊗ (Δ[n + 1] : SSet.{u})) ≫ deformation (hornPull n) = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ rfl ?_
  ext m ⟨b, x⟩
  refine stdSimplex.objEquiv.injective ?_
  ext k
  exact congrArg Fin.val (if_neg (c := ((1 : Fin 2) : ℕ) = 0 ∧
    (stdSimplex.asOrderHom x k : ℕ) = 1) (t := (0 : Fin (n + 2)))
    (e := stdSimplex.asOrderHom x k) fun h ↦ Nat.one_ne_zero h.1)

/-- Deforming towards a horn of positive index starts at the identity. -/
theorem atTime_zero_deformation_hornPush (i : Fin (n + 2)) :
    atTime 0 (B ⊗ (Δ[n + 1] : SSet.{u})) ≫ deformation (hornPush i) = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ rfl ?_
  ext m ⟨b, x⟩
  refine stdSimplex.objEquiv.injective ?_
  ext k
  exact congrArg Fin.val (if_neg (c := ((0 : Fin 2) : ℕ) = 1 ∧
    (stdSimplex.asOrderHom x k : ℕ) + 1 = i) (t := i)
    (e := stdSimplex.asOrderHom x k) fun h ↦ Nat.zero_ne_one h.1)

variable {F : S ⟶ S'} [InnerFibration F] [Quasicategory S] (hF : HasEquivalenceHornLifts F)

include hF

/-- A vertically invertible map on a relative horn of index `0` with all vertices lifts to a
vertically invertible map. -/
theorem exists_lift_horn_zero (A : B.Subcomplex)
    (hD : ∀ z : (B ⊗ (Δ[n + 1] : SSet.{u})) _⦋0⦌,
      z ∉ (A.unionProd (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex)).obj _ →
        HasLiftingProperty (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι (invertibleArrowsOver F))
    (f : (A.unionProd (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ S)
    (hf : IsVerticallyInvertible f) (v : B ⊗ (Δ[n + 1] : SSet.{u}) ⟶ S')
    (w : f ≫ F = (A.unionProd (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex)).ι ≫ v) :
    ∃ G : B ⊗ (Δ[n + 1] : SSet.{u}) ⟶ S,
      (A.unionProd (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex)).ι ≫ G = f ∧ G ≫ F = v ∧
        ∀ b e, IsEquivalenceEdge_o (Edge.mk' (G.app _ (B.σ 0 b, e))) := by
  let D := A.unionProd (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex)
  let ρ : B ⊗ (Δ[n + 1] : SSet.{u}) ⟶ (D : SSet.{u}) := Subcomplex.lift
    (lift (fst _ _) (lift (snd _ _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ hornPull n)) (by
      rintro m - ⟨⟨b, x⟩, rfl⟩
      refine Or.inl ⟨trivial, mem_horn_of_missing _ 1 one_ne_zero fun k ↦ ?_⟩
      change (if ((0 : Fin 2) : ℕ) = 0 ∧ (stdSimplex.asOrderHom x k : ℕ) = 1 then 0
        else stdSimplex.asOrderHom x k) ≠ (1 : Fin (n + 2))
      split_ifs with h
      · exact zero_ne_one
      · exact fun e ↦ h ⟨rfl, congrArg Fin.val e⟩)
  obtain ⟨G, hG, hGF, hGe⟩ := exists_lift_of_homotopy hF D hD f (ρ ≫ f)
    (deformedCylinder A (hornPull n) (hornPull_mem n) ≫ f)
    (isPointwiseInvertible_deformedCylinder hf _) rfl (by
      ext m ⟨⟨b, x⟩, hz⟩
      refine congrArg (f.app m) (Subtype.ext ?_)
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (atTime_one_deformation_hornPull (B := B) (n := n)) m)
          ((b, x) : (B ⊗ (Δ[n + 1] : SSet.{u})).obj m))
    (deformation (hornPull n) ≫ v) (by rw [Category.assoc, w]; rfl) (by
      rw [Category.assoc, w]; rfl)
  refine ⟨G, hG, hGF.trans ?_, fun b e ↦ hGe _ (hf b _ (ρ.app _ (B.σ 0 b, e)).2)⟩
  rw [← Category.assoc, atTime_one_deformation_hornPull, Category.id_comp]

omit hF

/-- The horn of shape `C × Λ²₀` made of a homotopy on one side and the constant one on the
other. -/
noncomputable def inverseHorn (h : Δ[1] ⊗ C ⟶ S) :
    ((⊥ : C.Subcomplex).unionProd (Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ S :=
  lift
  { app := fun m ↦ ↾fun z ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun k ↦ if (stdSimplex.asOrderHom z.1.2 k : ℕ) = 1 then (1 : Fin 2) else 0,
        fun a b hab ↦ by
          obtain ⟨c, hc, hmiss⟩ :=
              exists_missing_of_mem_horn (z.2.elim And.right fun hz ↦ hz.1.elim)
          have h₁ : (stdSimplex.asOrderHom z.1.2 a : ℕ) ≤ stdSimplex.asOrderHom z.1.2 b :=
            Fin.val_le_of_le ((stdSimplex.asOrderHom z.1.2).monotone hab)
          have ha := hmiss a
          have hb := hmiss b
          have hlt := (stdSimplex.asOrderHom z.1.2 b).isLt
          fin_cases c <;> simp [Fin.ext_iff] at hc ha hb <;> dsimp only <;> split_ifs <;>
            first | exact le_rfl | exact Fin.zero_le _ | omega⟩)
    naturality := fun _ _ _ ↦ rfl }
    (Subcomplex.ι _ ≫ fst _ _) ≫ h

/-- The last side of a filler of the horn made from a homotopy. -/
noncomputable def inverseSide (K : C ⊗ (Δ[2] : SSet.{u}) ⟶ S) : Δ[1] ⊗ C ⟶ S :=
  lift (snd _ _) (fst _ _ ≫ stdSimplex.map (SimplexCategory.δ 0)) ≫ K

omit [Quasicategory S] in
/-- The last side of a filler runs backwards. -/
theorem atTime_inverseSide {h : Δ[1] ⊗ C ⟶ S} {K : C ⊗ (Δ[2] : SSet.{u}) ⟶ S}
    (hK : ((⊥ : C.Subcomplex).unionProd (Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex)).ι ≫ K =
      inverseHorn h) :
    atTime 0 C ≫ inverseSide K = atTime 1 C ≫ h ∧
      atTime 1 C ≫ inverseSide K = atTime 0 C ≫ h := by
  let D := (⊥ : C.Subcomplex).unionProd (Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex)
  constructor
  · ext m c
    let z : (D : SSet.{u}).obj m := ⟨(c, (const (stdSimplex.obj₀Equiv.symm 1)).app m c),
      Or.inl ⟨trivial, mem_horn_of_missing _ 2 (by decide) fun k e ↦
        (by decide : (1 : Fin 3) ≠ 2) e⟩⟩
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app hK m) z).trans ?_)
    · refine congrArg (K.app m) (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))
      ext k; rfl
    · refine congrArg (h.app m) (Prod.ext (stdSimplex.objEquiv.injective ?_) rfl)
      ext k; rfl
  · ext m c
    let z : (D : SSet.{u}).obj m := ⟨(c, (const (stdSimplex.obj₀Equiv.symm 2)).app m c),
      Or.inl ⟨trivial, mem_horn_of_missing _ 1 (by decide) fun k e ↦
        (by decide : (2 : Fin 3) ≠ 1) e⟩⟩
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app hK m) z).trans ?_)
    · refine congrArg (K.app m) (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))
      ext k; rfl
    · refine congrArg (h.app m) (Prod.ext (stdSimplex.objEquiv.injective ?_) rfl)
      ext k; rfl

include hF

/-- The horn made from a pointwise invertible homotopy lifts. -/
theorem IsPointwiseInvertible.exists_inverse_lift {h : Δ[1] ⊗ C ⟶ S}
    (hh : IsPointwiseInvertible h) (K : C ⊗ (Δ[2] : SSet.{u}) ⟶ S')
    (w : inverseHorn h ≫ F =
      ((⊥ : C.Subcomplex).unionProd (Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex)).ι ≫ K) :
    ∃ G : C ⊗ (Δ[2] : SSet.{u}) ⟶ S,
      ((⊥ : C.Subcomplex).unionProd (Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex)).ι ≫ G =
        inverseHorn h ∧ G ≫ F = K ∧ IsPointwiseInvertible (inverseSide G) := by
  obtain ⟨G, hG, hGF, hGe⟩ := exists_lift_horn_zero hF (⊥ : C.Subcomplex) (fun z hz ↦
      (hz (Or.inl ⟨trivial, by rw [horn_obj_zero]; trivial⟩)).elim) (inverseHorn h)
          (fun b e he ↦ hh.isEquivalenceEdge_app _ b)
    K w
  exact ⟨G, hG, hGF, fun c ↦ hGe c _⟩

/-- A vertically invertible map on a relative horn of any index lifts over a vertically invertible
map to such a map, if invertible edges lift at the vertices outside it. -/
theorem exists_lift_horn [Quasicategory S'] (hS' : HasEquivalenceHornFillers S')
    (A : B.Subcomplex) (i : Fin (n + 2))
    (hD : ∀ z : (B ⊗ (Δ[n + 1] : SSet.{u})) _⦋0⦌,
      z ∉ (A.unionProd (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex)).obj _ →
        HasLiftingProperty (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι (invertibleArrowsOver F))
    (f : (A.unionProd (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ S)
    (hf : IsVerticallyInvertible f) (v : B ⊗ (Δ[n + 1] : SSet.{u}) ⟶ S')
    (he : ∀ b e, IsEquivalenceEdge_o (Edge.mk' (v.app _ (B.σ 0 b, e))))
    (w : f ≫ F = (A.unionProd (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex)).ι ≫ v) :
    ∃ G : B ⊗ (Δ[n + 1] : SSet.{u}) ⟶ S,
      (A.unionProd (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex)).ι ≫ G = f ∧ G ≫ F = v ∧
        ∀ b e, IsEquivalenceEdge_o (Edge.mk' (G.app _ (B.σ 0 b, e))) := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact exists_lift_horn_zero hF A hD f hf v w
  have hi' : 0 < (i : ℕ) := Fin.pos_iff_ne_zero.2 hi
  let D := A.unionProd (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex)
  let ρ : B ⊗ (Δ[n + 1] : SSet.{u}) ⟶ (D : SSet.{u}) := Subcomplex.lift
    (lift (fst _ _) (lift (snd _ _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ hornPush i)) (by
      rintro m - ⟨⟨b, x⟩, rfl⟩
      refine Or.inl ⟨trivial, mem_horn_of_missing _ ⟨i - 1, by omega⟩
        (fun h ↦ by have := congrArg Fin.val h; simp only at this; omega) fun k h ↦ ?_⟩
      have : (if ((1 : Fin 2) : ℕ) = 1 ∧ (stdSimplex.asOrderHom x k : ℕ) + 1 = i then i
          else stdSimplex.asOrderHom x k : Fin (n + 2)) = ⟨i - 1, by omega⟩ := h
      have := congrArg Fin.val this
      have h₁ : ((1 : Fin 2) : ℕ) = 1 := rfl
      split_ifs at * <;> simp only at * <;> omega)
  let h := deformedCylinder A (hornPush i) hornPush_mem ≫ f
  have hh : IsPointwiseInvertible h := isPointwiseInvertible_deformedCylinder hf _
  let h' := deformation (hornPush i) ≫ v
  have hh' : IsPointwiseInvertible h' := fun c ↦ he c.1 _
  obtain ⟨K, hK, -, -⟩ := hh'.exists_inverse_lift hS'.lifts_from (terminal.from _)
    (terminal.hom_ext _ _)
  obtain ⟨G', hG', hGF', hr⟩ := hh.exists_inverse_lift hF (D.ι ▷ _ ≫ K) (by
    ext m ⟨z, hz⟩
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hK m)
      ⟨(z.1.1, z.2), hz.elim Or.inl fun hz ↦ hz.1.elim⟩).symm
    exact ConcreteCategory.congr_hom (NatTrans.congr_app w m) _)
  obtain ⟨G, hG, hGF, hGe⟩ := exists_lift_of_homotopy hF D hD f (ρ ≫ f) (inverseSide G') hr
    ((atTime_inverseSide hG').1.trans rfl) ((atTime_inverseSide hG').2.trans (by
      ext m ⟨⟨b, x⟩, hz⟩
      refine congrArg (f.app m) (Subtype.ext ?_)
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (atTime_zero_deformation_hornPush (B := B) i) m)
          ((b, x) : (B ⊗ (Δ[n + 1] : SSet.{u})).obj m)))
    (inverseSide K) ((atTime_inverseSide hK).1.trans (by rw [Category.assoc, w]; rfl))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hGF').trans rfl))
  refine ⟨G, hG, hGF.trans ?_, fun b e ↦ hGe _ (hf b _ (ρ.app _ (B.σ 0 b, e)).2)⟩
  rw [(atTime_inverseSide hK).2, ← Category.assoc, atTime_zero_deformation_hornPush,
    Category.id_comp]

omit hF [InnerFibration F]

/-- A vertically invertible map on a relative horn of any index extends to a vertically
invertible map. -/
theorem exists_extension_horn (hS : HasEquivalenceHornFillers S) (A : B.Subcomplex)
    (i : Fin (n + 2))
    (f : (A.unionProd (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ S)
    (hf : IsVerticallyInvertible f) :
    ∃ G : B ⊗ (Δ[n + 1] : SSet.{u}) ⟶ S,
      (A.unionProd (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex)).ι ≫ G = f ∧
        ∀ b e, IsEquivalenceEdge_o (Edge.mk' (G.app _ (B.σ 0 b, e))) := by
  have : Quasicategory (⊤_ SSet.{u}) :=
    ⟨fun _ _ _ _ _ ↦ ⟨terminal.from _, terminal.hom_ext _ _⟩⟩
  obtain ⟨G, hG, -, hGe⟩ := exists_lift_horn hS.lifts_from (S' := ⊤_ SSet.{u})
    (fun _ _ _ ↦ ⟨terminal.from _, terminal.hom_ext _ _⟩) A i
    (fun _ _ ↦ hasLiftingProperty_invertibleArrowsOver_point) f hf (terminal.from _)
    (fun b e ↦ by
      exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _)
        (yonedaEquiv.symm.injective (terminal.hom_ext _ _)) (isEquivalenceEdge_σ
          ((terminal.from (Δ[0] : SSet.{u})).app _ (stdSimplex.obj₀Equiv.symm 0))))
    (terminal.hom_ext _ _)
  exact ⟨G, hG, hGe⟩

end SSet
