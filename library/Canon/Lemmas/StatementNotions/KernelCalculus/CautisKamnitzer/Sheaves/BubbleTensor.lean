/-
The derived tensor product in a cap composed with its cup.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CapPiece
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.ExcessTriple
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.BubbleTwist
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CapCoefficient
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CompositePairing
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ProjectionsFree
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientPullback
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.ConormalBundle

/-!
# The derived tensor product in a cap composed with its cup

On `Y_{n+2} × (Y_n × Y_n)` the derived pullbacks of the sheaves of a cap and of a cup are sheaves
on two loci in the divisor of the cap, which meet in the locus of the bubble with one excess
dimension.  So their derived tensor product is `E' ⊗ E^∨` on that locus in degree zero, and in
degree minus one, the conormal line of the divisor cancelling `E' ⊗ E^∨`, its structure sheaf
twisted by `-d`, that is by the weight of `z`.

## Main definitions and results

* `KernelCalculus.CautisKamnitzer.bubbleTensor`, with `nonempty_bubbleTensor_iso`
* `KernelCalculus.CautisKamnitzer.nonempty_homology_zero_bubbleTensor`
* `KernelCalculus.CautisKamnitzer.nonempty_homology_neg_one_bubbleTensor`
* `KernelCalculus.CautisKamnitzer.isZero_homology_bubbleTensor`
-/

noncomputable section

open AlgebraicGeometry GradedRingDiagram KernelCalculus.AlgebraicGeometry.GradedRingDiagram
  CategoryTheory Matrix MonoidalCategory

open scoped TensorProduct

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram.Map

open _root_.AlgebraicGeometry.GradedRingDiagram.Map

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {P R : Type} [Preorder P] [Preorder R]
  (X : GradedRingDiagram P) (Y : GradedRingDiagram {s : Finset ι // s.Nonempty})
  (Z : GradedRingDiagram R)

omit [LinearOrder ι] [Fintype ι] [Nonempty ι] in
/-- The middle factor of the first two. -/
theorem proj₁₂_comp_snd : (proj₁₂ X Y Z).comp (snd X Y) = fst Y (X.prod Z) := by
  show Map.mk _ _ _ _ _ = Map.mk _ _ _ _ _
  congr 1
  funext U
  exact Algebra.TensorProduct.lift_comp_includeRight' _ _ fun _ _ => Commute.all _ _

omit [LinearOrder ι] [Fintype ι] [Nonempty ι] in
/-- The middle factor of the last two. -/
theorem proj₂₃_comp_fst : (proj₂₃ X Y Z).comp (fst Y Z) = fst Y (X.prod Z) := by
  show Map.mk _ _ _ _ _ = Map.mk _ _ _ _ _
  congr 1
  funext U
  exact Algebra.TensorProduct.lift_comp_includeLeft _ _ fun _ _ => Commute.all _ _

omit [LinearOrder ι] [Fintype ι] [Nonempty ι] in
/-- A function of the middle factor among those of the first two. -/
theorem proj₁₂_app_one_tmul (U : {s : Finset ι // s.Nonempty} × P × R) (r : Y.ring U.1) :
    (proj₁₂ X Y Z).app U ((1 : X.ring U.2.1) ⊗ₜ[ℂ] r) = (fst Y (X.prod Z)).app U r := by
  refine (Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => Commute.all _ _) _ _).trans ?_
  exact (congrArg (· * _) (map_one _)).trans (one_mul _)

omit [LinearOrder ι] [Fintype ι] [Nonempty ι] in
/-- A function of the middle factor among those of the last two. -/
theorem proj₂₃_app_tmul_one (U : {s : Finset ι // s.Nonempty} × P × R) (r : Y.ring U.1) :
    (proj₂₃ X Y Z).app U (r ⊗ₜ[ℂ] (1 : Z.ring U.2.2)) = (fst Y (X.prod Z)).app U r := by
  refine (Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => Commute.all _ _) _ _).trans ?_
  exact (congrArg (_ * ·) (map_one _)).trans (mul_one _)

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram.Map

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram.Subquotient

open _root_.AlgebraicGeometry.GradedRingDiagram.Subquotient

open KernelCalculus

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ] {S : X.Subquotient ι} {T : X.Subquotient κ} {L : X.Subquotient μ}
  {I J : ∀ U, Ideal (X.ring U)} {hI : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ I U, X.res h x ∈ I V}
  {M N : X.Modules} {C : DerivedCategory X.Modules}
  (hM : M = (S.restrictTo I hI).toModule) (hN : N = T.toModule)
  (hC : C = DerivedTensorOpen.derivedTensorSingle M N)

include hM hN hC

/-- `nonempty_homology_neg_one_iso` for objects equal to those there. -/
theorem ConormalBundle.nonempty_homology_neg_one_iso_of_eq {m : ℤ}
    (D : ConormalBundle S T L I J hI m) (K : ∀ U, Ideal (X.ring U))
    (hK : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ K U, X.res h x ∈ K V) (hKeq : ∀ U, K U = I U ⊔ J U)
    {M' : X.Modules} (hM' : M' = (L.restrictTo K hK).toModule) :
    Nonempty ((DerivedCategory.homologyFunctor X.Modules (-1)).obj C ≅ (X.twist m).obj M') := by
  subst hM hN hC hM'
  exact D.nonempty_homology_neg_one_iso K @hK hKeq

omit [Fintype μ] in
/-- `isZero_homology_derivedTensor_restrictTo` for objects equal to those there. -/
theorem isZero_homology_of_eq
    (hS : ∀ U, ∃ g φ η, S.IsTrivialisedBy U g φ η) (hc : ∀ U, HasComponents (I U))
    {n : ℤ} (hT : ∀ U, ∃ g φ η J, T.IsCyclicBy U g φ η J ∧
      ∀ (F : CochainComplex (ModuleCat.{0} (X.ring U)) ℤ) (_ : F.IsStrictlyLE 0)
        (_ : ∀ p, Module.Flat (X.ring U) (F.X p))
        (π : F ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
          (ModuleCat.of (X.ring U) (X.ring U ⧸ I U))), QuasiIso π →
        (((tensorRight (ModuleCat.of (X.ring U) (X.ring U ⧸ J))).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj F).ExactAt n) :
    Limits.IsZero ((DerivedCategory.homologyFunctor X.Modules n).obj C) := by
  subst hM hN hC
  exact isZero_homology_derivedTensor_restrictTo I @hI hS hc hT

omit hM hN hC [Fintype κ] [Fintype μ] in
/-- `nonempty_derivedPullback_iso` for sheaves equal to those there. -/
theorem nonempty_derivedPullback_iso_of_eq {Q : Type} [Preorder Q] {Y : GradedRingDiagram Q}
    (φ : Map Y X) [φ.HasFreeFunctions] (S : X.Subquotient ι)
    (hS : ∀ U : Q, ∃ (g c : ι → X.ring (φ.base U)) (η : ℤ) (I : Ideal (X.ring (φ.base U))),
      S.IsCyclicBy (φ.base U) g c η I) (hM : M = S.toModule) {N : Y.Modules}
    (hN : N = (S.pullbackSpan φ).toModule) :
    Nonempty ((derivedPullback φ).obj ((DerivedCategory.singleFunctor X.Modules 0).obj M) ≅
      (DerivedCategory.singleFunctor Y.Modules 0).obj N) := by
  subst hM hN
  exact nonempty_derivedPullback_iso φ S hS

omit hM hN hC in
/-- The derived tensor product of isomorphic objects. -/
theorem nonempty_derivedTensor_obj_iso {A A' B B' : DerivedCategory X.Modules}
    (a : Nonempty (A ≅ A')) (b : Nonempty (B ≅ B')) (hC : C = ((derivedTensor X).obj A').obj B') :
    Nonempty (((derivedTensor X).obj A).obj B ≅ C) := by
  subst hC
  exact ⟨((derivedTensor X).mapIso a.some).app _ ≪≫ ((derivedTensor X).obj _).mapIso b.some⟩

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram.Subquotient

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open KernelCalculus

open Chain

variable {N n : ℕ} (hN : n + 2 ≤ N) (hn : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ) (i : Fin (n + 1))

/-- The first two factors. -/
@[reducible] def bubblePair₁ :
    Map (bubbleDiagram hN hn d w) ((chartDiagram hn d w).prod (chartDiagram hN d w)) :=
  Map.proj₁₂ _ _ _

/-- The last two factors. -/
@[reducible] def bubblePair₂ :
    Map (bubbleDiagram hN hn d w) ((chartDiagram hN d w).prod (chartDiagram hn d w)) :=
  Map.proj₂₃ _ _ _

/-- The functions vanishing where the middle chain is related to the first one. -/
@[reducible] def capTripleIdeal (U : ChartSet (n + 2) × (ChartSet n × ChartSet n)) :
    Ideal ((bubbleDiagram hN hn d w).ring U) :=
  (locusIdeal hn hN (fun _ _ M L => InCapCorrespondence i M L)
    ((bubblePair₁ hN hn d w).base U)).map ((bubblePair₁ hN hn d w).app U).toRingHom

/-- The functions vanishing where the middle chain is related to the last one. -/
@[reducible] def cupTripleIdeal (U : ChartSet (n + 2) × (ChartSet n × ChartSet n)) :
    Ideal ((bubbleDiagram hN hn d w).ring U) :=
  (locusIdeal hN hn (fun _ _ L M => InCapCorrespondence i M L)
    ((bubblePair₂ hN hn d w).base U)).map ((bubblePair₂ hN hn d w).app U).toRingHom

theorem res_mem_capTripleIdeal {U V : ChartSet (n + 2) × (ChartSet n × ChartSet n)} (h : U ≤ V) :
    ∀ x ∈ capTripleIdeal hN hn d w i U,
      (bubbleDiagram hN hn d w).res h x ∈ capTripleIdeal hN hn d w i V :=
  (bubblePair₁ hN hn d w).res_mem_map (fun h x hx => res_mem_locusIdeal hn hN _ h x hx) h

theorem res_mem_cupTripleIdeal {U V : ChartSet (n + 2) × (ChartSet n × ChartSet n)} (h : U ≤ V) :
    ∀ x ∈ cupTripleIdeal hN hn d w i U,
      (bubbleDiagram hN hn d w).res h x ∈ cupTripleIdeal hN hn d w i V :=
  (bubblePair₂ hN hn d w).res_mem_map (fun h x hx => res_mem_locusIdeal hN hn _ h x hx) h

/-- The derived pullback of the sheaf of the cap, as a subquotient. -/
@[reducible] def capPullData : (bubbleDiagram hN hn d w).Subquotient (Fin 2 × Fin N) :=
  ((lineData hN d w i.castSucc).pullbackSpan (bubbleFst hN hn d w)).restrictTo
    (capTripleIdeal hN hn d w i) fun h => res_mem_capTripleIdeal hN hn d w i h

/-- The derived pullback of the sheaf of the cup, as a subquotient. -/
@[reducible] def cupPullData : (bubbleDiagram hN hn d w).Subquotient (Fin 2 × Fin N) :=
  ((dualLineData hN d w i.succ).pullbackSpan (bubbleFst hN hn d w)).restrictTo
    (cupTripleIdeal hN hn d w i) fun h => res_mem_cupTripleIdeal hN hn d w i h

/-- The derived tensor product of the pullbacks of the sheaves of the cap and of the cup. -/
@[reducible] def bubbleTensor : DerivedCategory (bubbleDiagram hN hn d w).Modules :=
  DerivedTensorOpen.derivedTensorSingle (capPullData hN hn d w i).toModule
    (cupPullData hN hn d w i).toModule

/-- The ideal of the locus of a cap contains the parts of pure weight of its functions. -/
theorem hasComponents_capLocus (U : ChartSet n × ChartSet (n + 2)) :
    HasComponents (X := (chartDiagram hn d w).prod (chartDiagram hN d w))
      (locusIdeal hn hN (fun _ _ M L => InCapCorrespondence i M L) U) := fun x hx k =>
  component_mem_locusIdeal d w (Rel := fun _ _ M L => InCapCorrespondence i M L)
    (fun A B _ _ f M L h => CapRel.map h hN f)
    (fun A _ u c hu M L h => ⟨fun k hk => by rw [member_scale, member_scale, h.1 k hk],
      fun k hk hk' => by
        rw [member_scale, member_scale, h.2 k hk hk', map_scaleEquiv_comap_shift hu]⟩) hx k

/-- The ideal of the locus of a cup contains the parts of pure weight of its functions. -/
theorem hasComponents_cupLocus (U : ChartSet (n + 2) × ChartSet n) :
    HasComponents (X := (chartDiagram hN d w).prod (chartDiagram hn d w))
      (locusIdeal hN hn (fun _ _ L M => InCapCorrespondence i M L) U) := fun x hx k =>
  component_mem_locusIdeal d w (Rel := fun _ _ L M => InCapCorrespondence i M L)
    (fun A B _ _ f L M h => CapRel.map h hN f)
    (fun A _ u c hu L M h => ⟨fun k hk => by rw [member_scale, member_scale, h.1 k hk],
      fun k hk hk' => by
        rw [member_scale, member_scale, h.2 k hk hk', map_scaleEquiv_comap_shift hu]⟩) hx k

/-- **The derived pullbacks are sheaves.** -/
theorem nonempty_bubbleTensor_iso :
    Nonempty (((derivedTensor (bubbleDiagram hN hn d w)).obj
        ((derivedPullback (bubblePair₁ hN hn d w)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (capSheaf hn d w hN i)))).obj
        ((derivedPullback (bubblePair₂ hN hn d w)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (cupSheaf hn d w hN i))) ≅
      bubbleTensor hN hn d w i) := by
  refine Subquotient.nonempty_derivedTensor_obj_iso
    (Subquotient.nonempty_derivedPullback_iso_of_eq (bubblePair₁ hN hn d w)
      (restrictToLocus d w hn hN (fun _ _ M L => InCapCorrespondence i M L)
        ((lineData hN d w i.castSucc).pullbackSpan
          (Map.snd (chartDiagram hn d w) (chartDiagram hN d w)))) (fun U => ?_)
      (M := capSheaf hn d w hN i) rfl (N := (capPullData hN hn d w i).toModule)
      (congrArg Subquotient.toModule ?_))
    (Subquotient.nonempty_derivedPullback_iso_of_eq (bubblePair₂ hN hn d w)
      (restrictToLocus d w hN hn (fun _ _ L M => InCapCorrespondence i M L)
        ((dualLineData hN d w i.succ).pullbackSpan
          (Map.fst (chartDiagram hN d w) (chartDiagram hn d w)))) (fun U => ?_)
      (M := cupSheaf hn d w hN i) rfl (N := (cupPullData hN hn d w i).toModule)
      (congrArg Subquotient.toModule ?_)) rfl
  · obtain ⟨c, e, c', e', η, η', h⟩ := exists_isCrossingBasis hN d w i (U.1, U.1)
    exact ⟨_, _, _, _, (h.isTrivialisedBy_line.pullback _).isCyclicBy_restrictTo _ _
      (hasComponents_capLocus hN hn d w i _)⟩
  · refine Eq.trans ?_ (Subquotient.restrictTo_pullback _ _ _ _).symm
    rw [Subquotient.pullback_pullback, Map.proj₁₂_comp_snd]
    rfl
  · obtain ⟨c, e, c', e', η, η', h⟩ := exists_isCrossingBasis hN d w i (U.1, U.1)
    exact ⟨_, _, _, _, (h.isTrivialisedBy_dual.pullback _).isCyclicBy_restrictTo _ _
      (hasComponents_cupLocus hN hn d w i _)⟩
  · refine Eq.trans ?_ (Subquotient.restrictTo_pullback _ _ _ _).symm
    rw [Subquotient.pullback_pullback, Map.proj₂₃_comp_fst]
    rfl

/-- The points of the locus of a cap. -/
theorem forall_mem_capLocus_iff (U : ChartSet n × ChartSet (n + 2)) (A : Type) [CommRing A]
    [Algebra ℂ A] (φ : chartOverlap hn U.1 ⊗[ℂ] chartOverlap hN U.2 →ₐ[ℂ] A) :
    (∀ x ∈ locusIdeal hn hN (fun _ _ M L => InCapCorrespondence i M L) U, φ x = 0) ↔
      CapRel i ((chartChain hn U.1).map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom)
        ((chartChain hN U.2).map (φ.comp Algebra.TensorProduct.includeRight).toRingHom) :=
  forall_mem_locusIdeal_iff (fun _ _ _ _ _ _ hM hL => exists_ideal_capRel i hN hM hL) U φ

/-- The points of the locus of a cup. -/
theorem forall_mem_cupLocus_iff (U : ChartSet (n + 2) × ChartSet n) (A : Type) [CommRing A]
    [Algebra ℂ A] (φ : chartOverlap hN U.1 ⊗[ℂ] chartOverlap hn U.2 →ₐ[ℂ] A) :
    (∀ x ∈ locusIdeal hN hn (fun _ _ L M => InCapCorrespondence i M L) U, φ x = 0) ↔
      CapRel i ((chartChain hn U.2).map (φ.comp Algebra.TensorProduct.includeRight).toRingHom)
        ((chartChain hN U.1).map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom) :=
  forall_mem_locusIdeal_iff (fun _ _ _ _ _ _ hL hM => exists_ideal_capRel i hN hM hL) U φ

/-- The points of both loci. -/
theorem forall_mem_sup_tripleIdeal_iff (U : ChartSet (n + 2) × (ChartSet n × ChartSet n))
    (A : Type) [CommRing A] [Algebra ℂ A] (ψ : (bubbleDiagram hN hn d w).ring U →ₐ[ℂ] A) :
    (∀ x ∈ capTripleIdeal hN hn d w i U ⊔ cupTripleIdeal hN hn d w i U, ψ x = 0) ↔
      IsCapPairPoint (chartChain hN U.1) (chartChain hn U.2.1) (chartChain hn U.2.2) i ψ :=
  forall_mem_tripleIdeal_iff (A := A) (Rel₁ := fun _ _ M L => CapRel i M L)
    (Rel₂ := fun _ _ L M => CapRel i M L)
    (I₁ := locusIdeal hn hN (fun _ _ M L => InCapCorrespondence i M L) (U.2.1, U.1))
    (I₂ := locusIdeal hN hn (fun _ _ L M => InCapCorrespondence i M L) (U.1, U.2.2))
    (M₀ := chartChain hn U.2.1) (K₀ := chartChain hN U.1) (L₀ := chartChain hn U.2.2)
    (forall_mem_capLocus_iff hN hn i (U.2.1, U.1)) (forall_mem_cupLocus_iff hN hn i (U.1, U.2.2)) ψ

/-- The two loci meet in that of the bubble. -/
theorem sup_tripleIdeal_eq (U : ChartSet (n + 2) × (ChartSet n × ChartSet n)) :
    capTripleIdeal hN hn d w i U ⊔ cupTripleIdeal hN hn d w i U =
      bubbleIdeal hN hn d w i U := by
  refine le_antisymm (fun x hx => Ideal.Quotient.eq_zero_iff_mem.1 ?_) fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.1 ?_
  · exact (forall_mem_sup_tripleIdeal_iff hN hn d w i U _
      (Ideal.Quotient.mkₐ ℂ (bubbleIdeal hN hn d w i U))).2
      ((forall_mem_bubbleIdeal_iff hN hn d w U _).1 fun y hy =>
        Ideal.Quotient.eq_zero_iff_mem.2 hy) x hx
  · exact (forall_mem_bubbleIdeal_iff hN hn d w U _).2
      ((forall_mem_sup_tripleIdeal_iff hN hn d w i U _ (Ideal.Quotient.mkₐ ℂ _)).1 fun y hy =>
        Ideal.Quotient.eq_zero_iff_mem.2 hy) x hx

/-- **Degree zero is `E' ⊗ E^∨` on the locus of the bubble.** -/
theorem nonempty_homology_zero_bubbleTensor :
    Nonempty ((DerivedCategory.homologyFunctor _ 0).obj (bubbleTensor hN hn d w i) ≅
      bubbleTwistSheaf hN hn d w i) := by
  obtain ⟨e⟩ := DerivedTensorOpen.nonempty_homology_zero_iso _ _
    (Subquotient.tensorPairing (capPullData hN hn d w i) (cupPullData hN hn d w i)) fun U => by
      obtain ⟨c, v, c', v', η, η', h⟩ := exists_isCrossingBasis hN d w i (U.1, U.1)
      exact ((h.isTrivialisedBy_line.pullback (bubbleFst hN hn d w)).isCyclicBy_restrictTo _ _
        ((hasComponents_capLocus hN hn d w i _).map _)).bijective_lift_tensorPairing
          ((h.isTrivialisedBy_dual.pullback (bubbleFst hN hn d w)).isCyclicBy_restrictTo _ _
            ((hasComponents_cupLocus hN hn d w i _).map _))
  refine ⟨e ≪≫ eqToIso (congrArg Subquotient.toModule ?_)⟩
  refine (Subquotient.restrictTo_tensor_restrictTo _ _ (hK := fun {U V} h x hx => by
    rw [sup_tripleIdeal_eq] at hx ⊢
    exact res_mem_bubbleIdeal hN hn d w h x hx)).trans ?_
  rw [Subquotient.pullback_tensor]
  exact Subquotient.restrictTo_congr _ (hJ := fun h x hx => res_mem_bubbleIdeal hN hn d w h x hx)
    (sup_tripleIdeal_eq hN hn d w i)

section Chart

variable (U : ChartSet (n + 2) × (ChartSet n × ChartSet n))
  {c e c' e' : Fin 2 × Fin N → chartOverlap hN U.1} {η η' : ℤ}
  (h : IsCrossingBasis hN d w i (U.1, U.1) c e c' e' η η')

include h

omit hn in
/-- The coefficient vanishes where the cap is defined. -/
theorem algHom_capCoefficient_eq_zero {A : Type} [CommRing A] [Algebra ℂ A]
    (θ : chartOverlap hN U.1 →ₐ[ℂ] A) {M : Chain A N n}
    (hM : CapRel i M ((chartChain hN U.1).map θ.toRingHom)) :
    θ (capCoefficient hN U.1 c' e) = 0 :=
  (h.isCapDivisor_capCoefficient A θ).1 (by
    rw [hM.mem (Nat.le_of_lt_succ i.2)]
    exact Submodule.map_comap_le _ _)

/-- The coefficient vanishes on the locus of a cap. -/
theorem one_tmul_capCoefficient_mem (V : ChartSet n) :
    (1 : chartOverlap hn V) ⊗ₜ[ℂ] capCoefficient hN U.1 c' e ∈
      locusIdeal hn hN (fun _ _ M L => InCapCorrespondence i M L) (V, U.1) :=
  fun _ _ _ φ hφ => algHom_capCoefficient_eq_zero hN d w i U h
    (φ.comp Algebra.TensorProduct.includeRight) hφ

/-- The coefficient vanishes on the locus of a cup. -/
theorem capCoefficient_tmul_one_mem (V : ChartSet n) :
    capCoefficient hN U.1 c' e ⊗ₜ[ℂ] (1 : chartOverlap hn V) ∈
      locusIdeal hN hn (fun _ _ L M => InCapCorrespondence i M L) (U.1, V) :=
  fun _ _ _ φ hφ => algHom_capCoefficient_eq_zero hN d w i U h
    (φ.comp Algebra.TensorProduct.includeLeft) hφ

/-- The coefficient vanishes on both loci. -/
theorem capCoefficient_mem_tripleIdeals :
    (bubbleFst hN hn d w).app U (capCoefficient hN U.1 c' e) ∈
      capTripleIdeal hN hn d w i U ⊓ cupTripleIdeal hN hn d w i U := by
  refine ⟨?_, ?_⟩
  · have e₁ := Map.proj₁₂_app_one_tmul (chartDiagram hn d w) (chartDiagram hN d w)
      (chartDiagram hn d w) U (capCoefficient hN U.1 c' e)
    exact e₁ ▸ Ideal.mem_map_of_mem ((bubblePair₁ hN hn d w).app U).toRingHom
      (one_tmul_capCoefficient_mem hN hn d w i U h U.2.1)
  · have e₂ := Map.proj₂₃_app_tmul_one (chartDiagram hn d w) (chartDiagram hN d w)
      (chartDiagram hn d w) U (capCoefficient hN U.1 c' e)
    exact e₂ ▸ Ideal.mem_map_of_mem ((bubblePair₂ hN hn d w).app U).toRingHom
      (capCoefficient_tmul_one_mem hN hn d w i U h U.2.2)

/-- The second locus is a piece of the zeros of the coefficient. -/
theorem exists_isAwayPiece_cupLocus :
    ∃ g, IsAwayPiece (Algebra.TensorProduct.includeLeft : chartOverlap hN U.1 →ₐ[ℂ]
        chartOverlap hN U.1 ⊗[ℂ] chartOverlap hn U.2.2).toRingHom
      (Ideal.span {capCoefficient hN U.1 c' e}) g
      (locusIdeal hN hn (fun _ _ L M => InCapCorrespondence i M L) (U.1, U.2.2)) := by
  obtain ⟨v, hv⟩ := U.1.2
  exact exists_isAwayPiece_capRel (Nat.le_of_lt_succ i.2) hN
    (isUniversalFor_chartChain hn U.2.2) (isUniversalFor_chartChain hN U.1)
    (Finset.mem_image_of_mem (wordFrame hN) hv) h.isCapDivisor_capCoefficient
    (forall_mem_cupLocus_iff hN hn i (U.1, U.2.2))

end Chart

/-- **The conormal section of the divisor of the cap.** -/
theorem nonempty_conormalBundle :
    Nonempty (Subquotient.ConormalBundle
      ((lineData hN d w i.castSucc).pullbackSpan (bubbleFst hN hn d w)) (cupPullData hN hn d w i)
      (Subquotient.unit _)
      (capTripleIdeal hN hn d w i) (cupTripleIdeal hN hn d w i)
      (fun h => res_mem_capTripleIdeal hN hn d w i h) (-d)) := by
  choose c e c' e' η η' h using fun V => exists_isCrossingBasis hN d w i (V, V)
  let f := bubbleFst hN hn d w
  refine ⟨{
    gen := fun U => f.app U ∘ e' U.1
    form := fun U => f.app U ∘ c' U.1
    wt := fun U => η' U.1
    isTrivialised := fun U => (h U.1).isTrivialisedBy_line.pullback f
    gen' := fun U => f.app U ∘ c U.1
    form' := fun U => f.app U ∘ e U.1
    wt' := fun U => -η U.1
    isCyclic := fun U => ((h U.1).isTrivialisedBy_dual.pullback f).isCyclicBy_restrictTo _ _
      ((hasComponents_cupLocus hN hn d w i _).map _)
    hasComponents := fun U => (hasComponents_capLocus hN hn d w i _).map _
    lineGen := fun _ _ => 1
    lineForm := fun _ _ => 1
    lineWt := fun _ => 0
    isTrivialisedLine := fun U => Subquotient.isTrivialisedBy_unit U
    elt := fun U => f.app U (capCoefficient hN U.1 (c' U.1) (e U.1))
    elt_mem_piece := fun U => ?_
    elt_mem := fun U => (capCoefficient_mem_tripleIdeals hN hn d w i U (h U.1)).1
    elt_mem' := fun U => (capCoefficient_mem_tripleIdeals hN hn d w i U (h U.1)).2
    inf_le := fun U => ?_
    regular := fun U => ?_
    compatible := fun {U V} hUV => ?_ }⟩
  · rw [show 0 + -d - (η' U.1 + -η U.1) = η U.1 - d - η' U.1 by ring]
    exact f.app_mem_piece (h U.1).capCoefficient_mem_piece
  · obtain ⟨g, hg⟩ := exists_isAwayPiece_cupLocus hN hn d w i U (h U.1)
    exact (excess_tripleIdeal (h U.1).isSMulRegular_capCoefficient
      (one_tmul_capCoefficient_mem hN hn d w i U (h U.1) U.2.1) hg).1
  · obtain ⟨g, hg⟩ := exists_isAwayPiece_cupLocus hN hn d w i U (h U.1)
    exact (excess_tripleIdeal (h U.1).isSMulRegular_capCoefficient
      (one_tmul_capCoefficient_mem hN hn d w i U (h U.1) U.2.1) hg).2
  · simp only [dotProduct, Function.comp_apply, map_one, mul_one, Finset.univ_unique,
      Finset.sum_singleton, one_smul]
    obtain ⟨x, hx, he⟩ := (h V.1).exists_capCoefficient_smul_sub
      ((h U.1).res hN d w i (V := (V.1, V.1)) ⟨hUV.1, hUV.1⟩)
    let a := f.app V (capCoefficient hN V.1 (chartRes hN hUV.1 ∘ c' U.1)
      (chartRes hN hUV.1 ∘ e U.1))
    have key : a • (f.app V ∘ x) ∈ _ :=
      Subquotient.smul_mem_den_tensor_idealPart
        (S := (lineData hN d w i.castSucc).pullbackSpan f)
        (T := (dualLineData hN d w i.succ).pullbackSpan f)
        (I := capTripleIdeal hN hn d w i) (J := cupTripleIdeal hN hn d w i)
        (hI := fun h => res_mem_capTripleIdeal hN hn d w i h)
        (hJ := fun h => res_mem_cupTripleIdeal hN hn d w i h) (U := V) (a := a)
        (capCoefficient_mem_tripleIdeals hN hn d w i V
          ((h U.1).res hN d w i (V := (V.1, V.1)) ⟨hUV.1, hUV.1⟩)).1 (x := f.app V ∘ x) (by
          rw [Subquotient.pullback_tensor]
          exact Submodule.subset_span ⟨x, hx, rfl⟩)
    refine Eq.mp (congrArg (· ∈ _) (funext fun p => ?_)) key
    let φ : chartOverlap hN V.1 →+* (bubbleDiagram hN hn d w).ring V := (f.app V).toRingHom
    let ψ : chartOverlap hN U.1 →+* (bubbleDiagram hN hn d w).ring U := (f.app U).toRingHom
    let ρ : (bubbleDiagram hN hn d w).ring U →+* (bubbleDiagram hN hn d w).ring V :=
      ((bubbleDiagram hN hn d w).res hUV).toRingHom
    have hρ (r : chartOverlap hN U.1) : ρ (ψ r) = φ (chartRes hN hUV.1 r) := f.natural hUV r
    show φ (capCoefficient hN V.1 (chartRes hN hUV.1 ∘ c' U.1) (chartRes hN hUV.1 ∘ e U.1)) *
        φ (x p) =
      ρ (ψ (capCoefficient hN U.1 (c' U.1) (e U.1)) * (ψ (e' U.1 p.1) * ψ (c U.1 p.2))) -
        φ (capCoefficient hN V.1 (c' V.1) (e V.1)) * (φ (e' V.1 p.1) * φ (c V.1 p.2))
    rw [map_mul, map_mul, hρ, hρ, hρ, chartRes_capCoefficient]
    refine (map_mul φ _ _).symm.trans ((congrArg φ (congrFun he p)).symm.trans ?_)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, capGen, Function.comp_apply, map_sub,
      map_mul]

/-- **Degree minus one is the structure sheaf of the bubble, twisted by `-d`.** -/
theorem nonempty_homology_neg_one_bubbleTensor :
    Nonempty ((DerivedCategory.homologyFunctor _ (-1)).obj (bubbleTensor hN hn d w i) ≅
      ((bubbleDiagram hN hn d w).twist (-d)).obj (bubbleSheaf hN hn d w i)) := by
  obtain ⟨D⟩ := nonempty_conormalBundle hN hn d w i
  exact D.nonempty_homology_neg_one_iso_of_eq (C := bubbleTensor hN hn d w i)
    (M := (capPullData hN hn d w i).toModule) (N := (cupPullData hN hn d w i).toModule) rfl rfl rfl
    (bubbleIdeal hN hn d w i) (fun h x hx => res_mem_bubbleIdeal hN hn d w h x hx)
    (fun U => (sup_tripleIdeal_eq hN hn d w i U).symm) (M' := bubbleSheaf hN hn d w i) rfl

/-- **The other degrees vanish.** -/
theorem isZero_homology_bubbleTensor {k : ℤ} (h₀ : k ≠ 0) (h₁ : k ≠ -1) :
    Limits.IsZero ((DerivedCategory.homologyFunctor _ k).obj (bubbleTensor hN hn d w i)) := by
  rcases lt_or_gt_of_ne h₀ with hk | hk
  swap
  · exact DerivedTensorOpen.isZero_homology_of_pos _ _ hk
  obtain ⟨D⟩ := nonempty_conormalBundle hN hn d w i
  refine Subquotient.isZero_homology_of_eq (C := bubbleTensor hN hn d w i)
    (M := (capPullData hN hn d w i).toModule) (N := (cupPullData hN hn d w i).toModule) rfl rfl rfl
    (fun U => ⟨_, _, _, D.isTrivialised U⟩) D.hasComponents
    fun U => ⟨_, _, _, _, D.isCyclic U, fun F hF₀ hF π hπ => ?_⟩
  obtain ⟨c, e, c', e', η, η', h⟩ := exists_isCrossingBasis hN d w i (U.1, U.1)
  obtain ⟨g, hg⟩ := exists_isAwayPiece_cupLocus hN hn d w i U h
  exact @exactAt_tensorRight_triple (chartOverlap hn U.2.1) (chartOverlap hN U.1)
    (chartOverlap hn U.2.2) _ _ _ _ _ _
    (locusIdeal hn hN (fun _ _ M L => InCapCorrespondence i M L) (U.2.1, U.1)) _ _ g
    h.isSMulRegular_capCoefficient hg k (by omega) F hF₀ hF π hπ

end KernelCalculus.CautisKamnitzer

end
