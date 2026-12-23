import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ContractibleIndex
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoreKan
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceTriangle
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SpecialHorn
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.InitialVertexEdges
import Canon.Other.Proofs.Lemmas.HigherCategory.Homotopic

/-!
# Colimits of diagrams of equivalences over contractible indices

A diagram over a weakly contractible index which sends every edge to an equivalence has a cocone
all whose legs are equivalences, and such a cocone is a colimit cocone; conversely all legs of a
colimit cocone of such a diagram are equivalences.

See more: Lurie, *Higher topos theory*, Corollary 4.4.4.10.

## Main results

* `SSet.exists_cylinder_of_equivalences`
* `SSet.isColimitCylinder_of_equivalences`
* `SSet.IsColimitCylinder.isEquivalenceEdge_leg`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {K X : SSet.{u}} [Quasicategory X]

/-- The edge of a cylinder over a vertex of its base. -/
abbrev leg (k : K ⊗ Δ[1] ⟶ X) (x : K _⦋0⦌) : X _⦋1⦌ :=
  k.app (op ⦋1⦌) (K.σ 0 x, stdSimplex.objMk₁ 1)

/-- A cylinder on a contractible index with constant end and invertible legs is a colimit
cylinder. -/
theorem isColimitCylinder_of_equivalences
    (hK : ∀ x : X _⦋0⦌, IsColimitCylinder (const x : K ⊗ Δ[1] ⟶ X) x)
    {k : K ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌} (hk : ι₁ ≫ k = const z)
    (hleg : ∀ x, IsEquivalenceEdge_o (Edge.mk' (leg k x))) : IsColimitCylinder k z := by
  let S : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ K ⊗ Δ[1] :=
    lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ Canon.intervalMax)
  have hs₀ : ι₀ ≫ S = 𝟙 _ := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, e⟩ ↦ Prod.ext rfl ?_
    refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i ↦ ?_)))
    exact max_eq_left (Fin.zero_le _)
  have hs₁ : ι₁ ≫ S = fst _ _ ≫ ι₁ := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, e⟩ ↦ Prod.ext rfl ?_
    refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i ↦ ?_)))
    exact max_eq_right (Fin.le_last _)
  let L : Homotopy k (const z : K ⊗ Δ[1] ⟶ X) := Homotopy.ofCylinder (S ≫ k)
    (by rw [reassoc_of% hs₀]) (by rw [reassoc_of% hs₁, hk, comp_const])
  have hz : IsEquivalenceEdge_o (Edge.id z) := ⟨Edge.InvStruct.invStructId _⟩
  have hL : L.IsInvertible := by
    rintro ⟨x, e⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective e
    fin_cases i
    · refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ (hleg x)
      refine congrArg (k.app (op ⦋1⦌)) (Prod.ext ?_ (stdSimplex.objEquiv.injective ?_))
      · exact (Edge.id_edge x).symm
      · ext j; fin_cases j <;> rfl
    · refine isEquivalenceEdge_of_edge_eq ?_ hz
      rw [Edge.id_edge]
      refine Eq.trans ?_ (congrArg (k.app (op ⦋1⦌)) (Prod.ext (x := (ι₁ : K ⟶ _).app _ (K.σ 0 x))
        (Edge.id_edge x).symm (stdSimplex.objEquiv.injective ?_)))
      · rw [← NatTrans.comp_app_apply, hk, const_app]
        exact congrArg (fun g ↦ X.map (Quiver.Hom.op g) z) (Subsingleton.elim _ _)
      · ext j; fin_cases j <;> rfl
  refine (IsColimitCylinder.iff_of_homotopy L hL (Edge.id z) hz ?_).2 (hK z)
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, e⟩ ↦ ?_
  refine Eq.trans (congrArg (k.app m) (Prod.ext (y := ((ι₁ : K ⟶ _).app m x)) rfl
    (stdSimplex.objEquiv.injective ?_))) ?_
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
    exact max_eq_left (Fin.le_last _)
  · rw [← NatTrans.comp_app_apply, hk, Edge.id_edge, const_app]
    refine Eq.trans ?_ (X.map_comp_apply (SimplexCategory.σ (0 : Fin 1)).op
      (stdSimplex.objEquiv e).op z)
    exact congrArg (fun g ↦ X.map (Quiver.Hom.op g) z) (Subsingleton.elim _ _)

/-- A diagram of equivalences over a weakly contractible index has a cylinder to a constant one
with invertible legs. -/
theorem exists_cylinder_of_equivalences (hK : Canon.IsWeakEquivalence (terminal.from K))
    (f : K ⟶ X) (hf : ∀ e : K _⦋1⦌, IsEquivalenceEdge_o (Edge.mk' (f.app _ e))) :
    ∃ (z : X _⦋0⦌) (k : K ⊗ Δ[1] ⟶ X), ι₀ ≫ k = f ∧ ι₁ ≫ k = const z ∧
      ∀ e : (K ⊗ Δ[1]) _⦋1⦌, IsEquivalenceEdge_o (Edge.mk' (k.app _ e)) := by
  have : KanComplex (X.core : SSet.{u}) := kanComplex_core hasEquivalenceHornFillers
  have hcore : Subcomplex.range f ≤ X.core := by
    rintro m _ ⟨x, rfl⟩ g
    exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' (f.app _ (K.map g.op x)))
      (NatTrans.naturality_apply f g.op x) (hf _)
  let t : ⊤_ SSet.{u} ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  obtain ⟨c, hc⟩ := (hK X.core this).2 (SSet.π₀.mk (Canon.ihomVertex (Subcomplex.lift f hcore)))
  induction c using Canon.π₀_ihom_induction with
  | h g =>
    rw [Canon.mapπ₀_pre_ihomVertex] at hc
    obtain ⟨H, hH₀, hH₁⟩ := (Canon.IsHomotopic.exists_homotopy (X := (X.core : SSet.{u}))
      (show Canon.IsHomotopic (Subcomplex.lift f hcore) (terminal.from K ≫ g) from hc.symm))
    let g₀ : (Δ[0] : SSet.{u}) ⟶ X := terminal.from _ ≫ g ≫ X.core.ι
    refine ⟨yonedaEquiv g₀, H ≫ X.core.ι, by rw [reassoc_of% hH₀]; rfl, ?_, fun e ↦ ?_⟩
    · rw [reassoc_of% hH₁, ← terminal.comp_from (stdSimplex.isTerminalObj₀.from K)]
      refine (Category.assoc _ _ _).trans ?_
      refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
      refine Eq.trans (congrArg (g₀.app m) (stdSimplex.objEquiv.injective
        (Subsingleton.elim _ (stdSimplex.objEquiv ((Δ[0] : SSet.{u}).map
          (SimplexCategory.const m.unop ⦋0⦌ 0).op (stdSimplex.objEquiv.symm (𝟙 _))))))) ?_
      exact NatTrans.naturality_apply g₀ _ _
    · exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (X.map_id_apply _ _)
        ((H.app _ e).2 (𝟙 _))

/-- The legs of a colimit cylinder of a diagram of equivalences over a contractible index are
equivalences. -/
theorem IsColimitCylinder.isEquivalenceEdge_leg (hK : Canon.IsWeakEquivalence (terminal.from K))
    (hK' : ∀ x : X _⦋0⦌, IsColimitCylinder (const x : K ⊗ Δ[1] ⟶ X) x)
    {k : K ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌} (hk : IsColimitCylinder k z)
    (hf : ∀ e : K _⦋1⦌, IsEquivalenceEdge_o (Edge.mk' ((ι₀ ≫ k).app _ e))) (x : K _⦋0⦌) :
    IsEquivalenceEdge_o (Edge.mk' (leg k x)) := by
  obtain ⟨H, hH, hη⟩ := hk.exists_homotopy
  obtain ⟨z', k', h₀', h₁', hk'⟩ := exists_cylinder_of_equivalences hK _ hf
  have hcol' := isColimitCylinder_of_equivalences hK' h₁' fun y ↦ hk' _
  obtain ⟨F', H', hH', hη'⟩ := hcol'
  obtain rfl : F' = ι₀ ≫ k := by rw [← H'.h₀, hH', h₀']
  obtain ⟨c⟩ := NerveCocone.edge_of_isInitialVertex hη (coconeSpace_o.ofHomotopy H')
  let s : CoconeSimplex (ι₀ ≫ k) (op ⦋1⦌) := c.edge
  have he : IsEquivalenceEdge_o (Edge.mk' s.apex) := isEquivalenceEdge_of_edge_eq (e := c.map
    (coconeSpace_o.apex _)) rfl
    ((isEquivalenceEdge_of_isInitialVertex hη hη' c).map fun I ↦ I.map (coconeSpace_o.apex _))
  -- the edge of the cylinder of `s` over `x` along two edges of the interval
  let v : ((Δ[1] : SSet.{u}) _⦋1⦌) → ((Δ[1] : SSet.{u}) _⦋1⦌) → X _⦋1⦌ := fun w e ↦
    s.hom.app (op ⦋1⦌) ((K.σ 0 x, w), e)
  have face : ∀ (a b : (Δ[1] : SSet.{u}) _⦋2⦌) (i : Fin 3),
      X.δ i (s.hom.app (op ⦋2⦌) ((K.σ 0 (K.σ 0 x), a), b)) =
        v ((Δ[1] : SSet.{u}).δ i a) ((Δ[1] : SSet.{u}).δ i b) := fun a b i ↦ by
    refine (NatTrans.naturality_apply s.hom (SimplexCategory.δ i).op _).symm.trans
      (congrArg (s.hom.app (op ⦋1⦌)) (Prod.ext (Prod.ext ?_ rfl) rfl))
    change K.δ i (K.σ 0 (K.σ 0 x)) = K.σ 0 x
    simp only [SimplicialObject.δ_def, SimplicialObject.σ_def, ← Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun g ↦ K.map (Quiver.Hom.op g) x) (Subsingleton.elim _ _)
  have hend : ∀ (i : Fin 2) (k₁ : K ⊗ Δ[1] ⟶ X) {z₁ : X _⦋0⦌} (H₁ : Homotopy (ι₀ ≫ k) (const z₁)),
      H₁.h = k₁ → (coconeSpace_o (ι₀ ≫ k)).δ i s = coconeSpace_o.ofHomotopy H₁ →
      v ((Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ i (stdSimplex.objMk₁ 1)))
        (stdSimplex.objMk₁ 1) = leg k₁ x := fun i k₁ z₁ H₁ hH₁ h ↦ by
    subst hH₁
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg CoconeSimplex.hom h) (op ⦋1⦌))
        (((K.σ 0 x, stdSimplex.objEquiv.symm (SimplexCategory.σ 0)), stdSimplex.objMk₁ 1) :
          ((K ⊗ stdSimplex.obj ⦋0⦌) ⊗ Δ[1]).obj (op ⦋1⦌)))
    refine congrArg (s.hom.app (op ⦋1⦌)) (Prod.ext (Prod.ext rfl ?_) rfl)
    apply stdSimplex.objEquiv.injective
    fin_cases i <;> ext j <;> fin_cases j <;> rfl
  have hbase : IsEquivalenceEdge_o (Edge.mk' (v (stdSimplex.objMk₁ 1) (stdSimplex.objMk₁ 2))) := by
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ (hf (K.σ 0 x))
    refine Eq.trans ?_ (congrArg (s.hom.app (op ⦋1⦌)) (Prod.ext
      (x := (ι₀ : K ⊗ stdSimplex.obj ⦋1⦌ ⟶ _).app _ (K.σ 0 x, stdSimplex.objMk₁ 1)) rfl
      (stdSimplex.objEquiv.injective ?_)))
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app s.hom_zero (op ⦋1⦌))
        ((K.σ 0 x, stdSimplex.objMk₁ 1) : (K ⊗ stdSimplex.obj ⦋1⦌) _⦋1⦌)).symm
    · ext j; fin_cases j <;> rfl
  have htop : IsEquivalenceEdge_o (Edge.mk' (v (stdSimplex.objMk₁ 1) (stdSimplex.objMk₁ 0))) := by
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ he
    refine Eq.trans ?_ (congrArg (s.hom.app (op ⦋1⦌)) (Prod.ext
      (x := (ι₁ : K ⊗ stdSimplex.obj ⦋1⦌ ⟶ _).app _ (K.σ 0 x, stdSimplex.objMk₁ 1)) rfl
      (stdSimplex.objEquiv.injective ?_)))
    · refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app s.hom_one (op ⦋1⦌)) _).symm
      refine (X.map_id_apply _ _).symm.trans (congrArg (fun g ↦ X.map (Quiver.Hom.op g) s.apex) ?_)
      ext j; fin_cases j <;> rfl
    · ext j; fin_cases j <;> rfl
  have hdiag : IsEquivalenceEdge_o (Edge.mk' (v (stdSimplex.objMk₁ 1) (stdSimplex.objMk₁ 1))) := by
    let a : (Δ[1] : SSet.{u}) _⦋2⦌ := stdSimplex.objMk₁ 1
    let b : (Δ[1] : SSet.{u}) _⦋2⦌ := stdSimplex.objMk₁ 2
    have key := Canon.isEquivalenceEdge_triangle (s.hom.app (op ⦋2⦌) ((K.σ 0 (K.σ 0 x), a), b)) (by
      rw [face]
      refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' (leg k' x)) ?_ (hk' _)
      refine (hend 0 k' H' hH' c.tgt_eq).symm.trans (congrArg₂ v ?_ ?_) <;>
        (apply stdSimplex.objEquiv.injective; ext j; fin_cases j <;> rfl))
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ (key.1 ?_)
    · refine (face a b 1).trans (congrArg₂ v ?_ ?_) <;>
        (apply stdSimplex.objEquiv.injective; ext j; fin_cases j <;> rfl)
    · refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ hbase
      refine Eq.trans ?_ (face a b 2).symm
      refine congrArg₂ v ?_ ?_ <;>
        (apply stdSimplex.objEquiv.injective; ext j; fin_cases j <;> rfl)
  let a : (Δ[1] : SSet.{u}) _⦋2⦌ := stdSimplex.objMk₁ 2
  let b : (Δ[1] : SSet.{u}) _⦋2⦌ := stdSimplex.objMk₁ 1
  have key := Canon.isEquivalenceEdge_triangle (s.hom.app (op ⦋2⦌) ((K.σ 0 (K.σ 0 x), a), b)) (by
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ htop
    refine Eq.trans ?_ (face a b 0).symm
    refine congrArg₂ v ?_ ?_ <;>
      (apply stdSimplex.objEquiv.injective; ext j; fin_cases j <;> rfl))
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ (key.2 ?_)
  · refine (face a b 2).trans (Eq.trans ?_ (hend 1 k H hH c.src_eq))
    refine congrArg₂ v ?_ ?_ <;>
      (apply stdSimplex.objEquiv.injective; ext j; fin_cases j <;> rfl)
  · refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ hdiag
    refine Eq.trans ?_ (face a b 1).symm
    refine congrArg₂ v ?_ ?_ <;>
      (apply stdSimplex.objEquiv.injective; ext j; fin_cases j <;> rfl)

end SSet
