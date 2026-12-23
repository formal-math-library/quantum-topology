import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap
import Canon.Lemmas.SatakeTheory.Existence.Spinor.ImageStages
import Canon.Lemmas.SatakeTheory.Existence.Spinor.OuterForm
import Canon.Lemmas.SatakeTheory.Existence.Spinor.SpinorExistence
import Canon.Lemmas.SatakeTheory.Existence.Spinor.SpinorMap

/-!
# Spinors between the bundles of a chain exist locally

In a chain of modifications at one point, near every prime of the parameters a product of vectors of
invertible length moves the sections of one bundle to those of another, over all chains that come
from the given one where one parameter is inverted.

## Main results

* `SatakeTheory.outerForm_nodePush`: the quadratic form along a morphism of chains.
* `SatakeTheory.exists_spinor_locally`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral QuadraticMap LanglandsTheory
open LanglandsTheory.ChainMoves (Disc)
open LanglandsTheory.Hecke (topNode)
open LanglandsTheory.LoopFamilies (imageHom imageHom_map imageSection imageSection_proj)
open LanglandsStatement.FactorisationOperation (colour Label labelMap)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.OneLabel (wholeDisc wholeDisc_punctured wholeDiscHom)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory

/-- All nodes agree off all labels. -/
theorem agreesOff_of_eq_univ {ρ : FactorisationOperation.{w}} {L : Set (Label ρ)}
    (hL : L = Set.univ) (n n' : ChainNode ρ) : ChainNode.AgreesOff n n' L :=
  fun _ _ _ _ _ => hL ▸ trivial

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {𝒜 : HalfFormAtlas X} {A B : ChainPoint.{u, w} X (hopfGroup k H)}
  {hA : (colour A.operation).isHecke = true} {hB : (colour B.operation).isHecke = true}
  {i : 𝒜.Chart} {d : ℕ} (b : Module.Basis (Fin d) k (adjointComodule k H))
  {β : Matrix (Fin d) (Fin d) k}
  (hβ : (Matrix.of (FDComod.coeff (adjointComodule k H) b)).transpose * β.map (algebraMap k H) *
    Matrix.of (FDComod.coeff (adjointComodule k H) b) = β.map (algebraMap k H))

omit [CharZero k] [Algebra.FiniteType k H] in
/-- With one label the node with all labels punctured goes to that node. -/
theorem topNode_le_lift_of_subsingleton [Subsingleton (Label A.operation)]
    (o : A.operation ⟶ B.operation) : topNode hA ≤ (topNode hB).lift o :=
  ⟨Set.subset_univ _, fun _ _ _ => ⟨0, trivial, Subsingleton.elim _ _⟩,
    fun _ _ _ _ _ => ⟨0, trivial, Subsingleton.elim _ _⟩⟩

variable [IsAlgClosed k]

/-- **The quadratic form off the point is kept** by morphisms of chains. -/
theorem outerForm_nodePush (hone : (wholeDisc A).points.card = 1)
    (hone' : (wholeDisc B).points.card = 1) (hi : 𝒜.mem i (wholeDisc A)) (f : ChainPoint.Hom A B)
    (h : topNode hA ≤ (topNode hB).lift f.operation) (s : OuterSections A hA) :
    outerForm 𝒜 B hB i b hβ (nodePush f h s) = f.map.hom (outerForm 𝒜 A hA i b hβ s) := by
  have hi' := 𝒜.mem_of_hom (wholeDiscHom f) hi
  have h₁ := residue_change (wholeDiscHom f) (imageHom f h) (imageHom_map f h) hi hi'
    (wholeDisc_punctured A) hone (wholeDisc_punctured B) hone' (PointsDescend.toPunctureAll _) rfl
    (discForm (A.torsor (topNode hA)) b hβ s s)
  rw [𝒜.change_self hi', Units.val_one, map_one, one_pow, one_mul] at h₁
  have h₂ := two_mul_residueForm (D := wholeDisc B) 𝒜 i (B.torsor (topNode hB)) b hβ
    (nodePush f h s)
  have h₃ := two_mul_residueForm (D := wholeDisc A) 𝒜 i (A.torsor (topNode hA)) b hβ s
  refine (isUnit_two (wholeDisc B)).mul_left_cancel (h₂.trans ((congrArg (residue 𝒜 i (wholeDisc B))
    (discForm_nodePush b hβ f h s s)).trans (h₁.trans ((congrArg f.map.hom h₃.symm).trans ?_))))
  rw [map_mul, map_ofNat]
  rfl

include b in
omit [CharZero k] [IsAlgClosed k] in
/-- A bundle with a frame has no adjoint sections when the Lie algebra is zero. -/
theorem range_nodeRestrict_eq_bot [IsEmpty (Fin d)] {n N : ChainNode A.operation} (h : n ≤ N)
    (hs : ∃ s : Disc A n ⟶ (A.torsor n).tot, s ≫ (A.torsor n).proj = 𝟙 _) :
    LinearMap.range (nodeRestrict h) = ⊥ := by
  obtain ⟨s, hs⟩ := hs
  obtain ⟨γ, hγ⟩ := exists_map_of_section _ hs
  have := (LanglandsTheory.DiscSections.frameBasis γ hγ b).repr.toEquiv.subsingleton
  exact LinearMap.range_eq_bot.2 (LinearMap.ext fun x => by
    rw [Subsingleton.elim x 0, map_zero, map_zero])

variable [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
include hH

section

variable (hsymm : β.IsSymm) (hdet : IsUnit β.det) (hone : (wholeDisc A).points.card = 1)
  (hi : 𝒜.mem i (wholeDisc A)) {L : Set (Label A.operation)} (hL : L = Set.univ)
  {n n' : ChainNode A.operation} (hn : n.around L ≤ topNode hA) (hn' : n'.around L ≤ topNode hA)
  (hs : ∃ s : Disc A (n.around L) ⟶ (A.torsor (n.around L)).tot,
    s ≫ (A.torsor (n.around L)).proj = 𝟙 _)
  (hs' : ∃ s : Disc A (n'.around L) ⟶ (A.torsor (n'.around L)).tot,
    s ≫ (A.torsor (n'.around L)).proj = 𝟙 _)
include hsymm hdet hone hi hL hs

/-- The sections of a bundle with a frame are a Lagrangian lattice. -/
theorem isLagrangian_range_nodeRestrict :
    IsLagrangian (outerForm 𝒜 A hA i b hβ) (LinearMap.range (nodeRestrict hn)) :=
  (isPolarised_outerForm b hβ hH hsymm hdet hone hi hL (agreesOff_of_eq_univ hL n n) hn hn
    hs).isLagrangian

include hs' in
/-- Near a prime of the parameters, over all images that invert one parameter, the sections of one
bundle are moved to those of another. -/
theorem exists_forall_isSpinor_outerForm (l : Fin d) (p : Ideal A.algebra) [p.IsPrime] :
    ∃ r ∉ p, ∀ {R' V' : Type u} [CommRing R'] [Invertible (2 : R')] [AddCommGroup V'] [Module R' V']
      {σ : A.algebra →+* R'} {Q' : QuadraticForm R' V'} {g : OuterSections A hA →ₛₗ[σ] V'}
      {L₀' L₁' : Submodule R' V'}, IsUnit (σ r) →
      (∀ x, Q' (g x) = σ (outerForm 𝒜 A hA i b hβ x)) →
      IsLatticeImage Q' g (LinearMap.range (nodeRestrict hn)) L₀' →
      IsLatticeImage Q' g (LinearMap.range (nodeRestrict hn')) L₁' → IsLagrangian Q' L₀' →
      IsLagrangian Q' L₁' → ∃ c ∈ vectorGroup Q', ∃ ρ ν ε, IsSpinor Q' ρ ν ε c ∧
        L₀'.map (ρ : V' →ₗ[R'] V') = L₁' := by
  classical
  have H₀ := isPolarised_outerForm_and_exists_polar b hβ hH hsymm hdet hone hi hL
    (agreesOff_of_eq_univ hL n n') hn hn' hs
  refine exists_forall_isSpinor H₀.1.isLagrangian
    (isLagrangian_range_nodeRestrict b hβ hH hsymm hdet hone hi hL hn' hs') ?_ (fun m e f _ => ?_) p
  · -- vectors orthogonal to a dual system of the first lattice lie in the second
    obtain ⟨s⟩ := H₀.1.nonempty
    obtain ⟨t, -, e, f, -, -, ht⟩ := H₀.1.exists_system s ∅
    refine ⟨Finset.univ.image f, ?_⟩
    rintro _ ⟨x, rfl⟩ hx
    obtain ⟨q, hq, rfl⟩ := (ht x).2 fun i => hx _ (Finset.mem_image_of_mem f (Finset.mem_univ i))
    exact ⟨q.2, ((H₀.1.mem_iff q).1 (t.2.1 hq)).symm⟩
  · obtain ⟨x, hxf, hy⟩ := H₀.2 l (Finset.univ.image f)
    exact ⟨_, ⟨⟨x, rfl⟩, fun i => hxf _ (Finset.mem_image_of_mem f (Finset.mem_univ i))⟩, hy⟩

/-- Along a morphism of chains the lattices of sections are spanned by the images of those before,
up to sections orthogonal to given ones. -/
theorem isLatticeImage_nodePush (f : ChainPoint.Hom A B) (hone' : (wholeDisc B).points.card = 1)
    {L' : Set (Label B.operation)} (hL' : L' = Set.univ) (hLL : L = labelMap f.operation '' L')
    {m m' : ChainNode B.operation} (hm : m.around L' ≤ topNode hB) (hm' : m'.around L' ≤ topNode hB)
    (hb : n.around L ≤ (m.around L').lift f.operation)
    (ha : n'.around L ≤ (m'.around L').lift f.operation)
    (ht : topNode hA ≤ (topNode hB).lift f.operation) :
    IsLatticeImage (outerForm 𝒜 B hB i b hβ) (nodePush f ht) (LinearMap.range (nodeRestrict hn))
        (LinearMap.range (nodeRestrict hm)) ∧
      IsLatticeImage (outerForm 𝒜 B hB i b hβ) (nodePush f ht) (LinearMap.range (nodeRestrict hn'))
        (LinearMap.range (nodeRestrict hm')) := by
  let _ := f.map.hom.toRingHom.toAlgebra
  have h := agreesOff_of_eq_univ hL n n'
  have h' := agreesOff_of_eq_univ hL' m m'
  obtain ⟨s, hs⟩ := hs
  refine isLatticeImage_of_isParamChange (isParamChange_pushSections hH f hLL h h' hb ha)
    (isPolarised_outerForm b hβ hH hsymm hdet hone hi hL h hn hn' ⟨s, hs⟩)
    (isPolarised_outerForm b hβ hH hsymm hdet hone' (𝒜.mem_of_hom (wholeDiscHom f) hi) hL' h' hm hm'
      ⟨imageSection f hb s hs, imageSection_proj f⟩)
    (exists_imageStage_le hH f hLL h h' hb ha) (g := nodePush f ht) (a := 1)
    (fun x => ?_) (fun x => ?_)
  · rw [Units.val_one, one_smul, pushSections_eq_nodePush]
    exact nodePush_nodeRestrict f hn hm hb ht x
  · rw [Units.val_one, one_smul, pushSections_eq_nodePush]
    exact nodePush_nodeRestrict f hn' hm' ha ht x

include hn hn' hs' in
/-- **Spinors exist locally.** Near a prime of the parameters a product of vectors of invertible
length moves the sections of one bundle to those of another, over all chains at one point that come
from the given one and invert one parameter. -/
theorem exists_spinor_locally [Subsingleton (Label A.operation)] (p : Ideal A.algebra) [p.IsPrime] :
    ∃ g ∉ p, ∀ (B : ChainPoint.{u, w} X (hopfGroup k H)) (f : ChainPoint.Hom A B)
      (hB : (colour B.operation).isHecke = true) (_ : (wholeDisc B).points.card = 1)
      (L' : Set (Label B.operation)) (_ : L' = Set.univ) (m m' : ChainNode B.operation)
      (hm : m.around L' ≤ topNode hB) (hm' : m'.around L' ≤ topNode hB),
      n.around L ≤ (m.around L').lift f.operation → n'.around L ≤ (m'.around L').lift f.operation →
      IsUnit (f.map.hom g) → ∃ c ∈ vectorGroup (outerForm 𝒜 B hB i b hβ), ∃ ρ ν ε,
        IsSpinor (outerForm 𝒜 B hB i b hβ) ρ ν ε c ∧
        (LinearMap.range (nodeRestrict hm)).map (ρ : _ →ₗ[B.algebra] _) =
          LinearMap.range (nodeRestrict hm') := by
  rcases isEmpty_or_nonempty (Fin d) with hd | ⟨⟨l⟩⟩
  · -- without adjoint sections there is nothing to move
    refine ⟨1, (Ideal.ne_top_iff_one p).1 Ideal.IsPrime.ne_top',
      fun B f hB _ L' _ m m' hm hm' h h' _ => ⟨1, one_mem _, 1, 1, 1, .one, ?_⟩⟩
    obtain ⟨s, hs⟩ := hs
    obtain ⟨s', hs'⟩ := hs'
    rw [range_nodeRestrict_eq_bot b hm ⟨imageSection f h s hs, imageSection_proj f⟩,
      range_nodeRestrict_eq_bot b hm' ⟨imageSection f h' s' hs', imageSection_proj f⟩,
      Submodule.map_bot]
  obtain ⟨r, hr, key⟩ :=
    exists_forall_isSpinor_outerForm b hβ hH hsymm hdet hone hi hL hn hn' hs hs' l p
  refine ⟨r, hr, fun B f hB hone' L' hL' m m' hm hm' h h' hu => ?_⟩
  let _ := (isUnit_two (wholeDisc B)).invertible
  have hLL : L = labelMap f.operation '' L' := hL.trans
    (Set.eq_univ_of_forall (s := labelMap f.operation '' L')
      fun _ => ⟨0, hL' ▸ trivial, Subsingleton.elim _ _⟩).symm
  have hi' := 𝒜.mem_of_hom (wholeDiscHom f) hi
  have ht := topNode_le_lift_of_subsingleton (hA := hA) (hB := hB) f.operation
  have hI := isLatticeImage_nodePush b hβ hH hsymm hdet hone hi hL hn hn' hs f hone' hL' hLL hm hm'
    h h' ht
  obtain ⟨s, hs⟩ := hs
  obtain ⟨s', hs'⟩ := hs'
  exact key (Q' := outerForm 𝒜 B hB i b hβ) (g := nodePush f ht) hu
    (outerForm_nodePush b hβ hone hone' hi f ht) hI.1 hI.2
    (isLagrangian_range_nodeRestrict b hβ hH hsymm hdet hone' hi' hL' hm
      ⟨imageSection f h s hs, imageSection_proj f⟩)
    (isLagrangian_range_nodeRestrict b hβ hH hsymm hdet hone' hi' hL' hm'
      ⟨imageSection f h' s' hs', imageSection_proj f⟩)

end

end SatakeTheory
