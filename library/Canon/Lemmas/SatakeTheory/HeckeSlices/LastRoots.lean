import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.RatioProducts
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.SemilinearLines
import Canon.Lemmas.LanglandsSpectral.HK.Segal.RootCover

/-!
# Roots of a map of chains on the curve from their last root and their disc

Let one Hecke colour act, so that a chain on the curve has a first and a last bundle, and let two
such chains with roots map to one chain on the disc of the colour, the second one over an
isomorphism of algebras.  Then a map of chains through which the first one maps to the disc has one
lift to the roots for every map of the last roots.

## Main results

* `SatakeTheory.HeckeSlices.existsUnique_source_of_ratioMap`: a map of invertible modules from one of
  their ratios.
* `SatakeTheory.HeckeSlices.existsUnique_rootedHom_of_last`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry MonoidalCategory ClassicalLanglands LanglandsStatement
open LanglandsSpectral
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.HeckeSlices

section Lines

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S}
  {M M' N N' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S N']

/-- The elements of an invertible module are the linear maps on its ratios. -/
theorem bijective_applyₗ [Module.Invertible S N] [Module.Invertible S N'] :
    Function.Bijective (LinearMap.applyₗ : N →ₗ[S] (N →ₗ[S] N') →ₗ[S] N') := by
  have := invertible_linearMap (R := S) (M := N) (M' := N')
  have := invertible_linearMap (R := S) (M := N →ₗ[S] N') (M' := N')
  refine Module.Invertible.bijective_of_surjective fun w => ?_
  obtain ⟨n, ξ, e, he⟩ := exists_sum_dual_eq_one S N'
  obtain ⟨m, η, f, hf⟩ := exists_sum_dual_eq_one S N
  refine ⟨∑ i, ∑ j, ξ i (w ((η j).smulRight (e i))) • f j, LinearMap.ext fun v => ?_⟩
  have h₁ : ∀ j, ∑ i, ξ i (w ((η j).smulRight (e i))) • v (f j) = η j (f j) • w v := fun j => by
    have h : ∀ i, ξ i (w ((η j).smulRight (e i))) • v (f j) =
        w ((η j).smulRight (ξ i (e i) • v (f j))) := fun i => by
      rw [dual_smul_comm, dual_smul_comm (ξ i) (e i), ← map_smul]
      exact congrArg w (LinearMap.ext fun z => smul_comm _ _ _)
    rw [Finset.sum_congr rfl fun i _ => h i, ← map_sum, ← map_smul]
    refine congrArg w (LinearMap.ext fun z => ?_)
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply]
    rw [← Finset.smul_sum, ← Finset.sum_smul, he, one_smul, ← map_smul, ← map_smul,
      dual_smul_comm]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.applyₗ_apply_apply]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => h₁ j, ← Finset.sum_smul, hf, one_smul]

/-- A map at the second end and one between the ratios give one at the first end. -/
theorem existsUnique_source_of_ratioMap [Module.Invertible R M] [Module.Invertible R M']
    [Module.Invertible S N] [Module.Invertible S N'] (φ' : M' →ₛₗ[σ] N')
    {Ψ : (M →ₗ[R] M') →ₛₗ[σ] (N →ₗ[S] N')} (hΨ : Submodule.span S (Set.range Ψ) = ⊤) :
    ∃! φ : M →ₛₗ[σ] N, ∀ u x, Ψ u (φ x) = φ' (u x) := by
  have := invertible_linearMap (R := R) (M := M) (M' := M')
  have := invertible_linearMap (R := S) (M := N) (M' := N')
  let e := LinearEquiv.ofBijective _ (bijective_applyₗ (S := S) (N := N) (N' := N'))
  let φ : M →ₛₗ[σ] N :=
    { toFun := fun x => e.symm (transfer hΨ φ' (LinearMap.applyₗ x))
      map_add' := fun x y => by rw [map_add, map_add, map_add]
      map_smul' := fun r x => by rw [map_smul, map_smulₛₗ, map_smul] }
  have hφ : ∀ x v, v (φ x) = transfer hΨ φ' (LinearMap.applyₗ x) v := fun x v =>
    LinearMap.congr_fun (e.apply_symm_apply (transfer hΨ φ' (LinearMap.applyₗ x))) v
  have h : ∀ u x, Ψ u (φ x) = φ' (u x) := fun u x =>
    (hφ x _).trans (transfer_apply hΨ φ' (LinearMap.applyₗ x) u)
  refine ⟨φ, h, fun f hf => LinearMap.ext fun x => e.injective (LinearMap.ext_on hΨ ?_)⟩
  rintro _ ⟨u, rfl⟩
  exact (hf u x).trans (h u x).symm

/-- The map at the first end spans when the other two do. -/
theorem span_range_source_of_ratioMap [Module.Invertible R M] [Module.Invertible S N]
    [Module.Invertible S N'] {φ' : M' →ₛₗ[σ] N'} (hφ' : Submodule.span S (Set.range φ') = ⊤)
    {Ψ : (M →ₗ[R] M') →ₛₗ[σ] (N →ₗ[S] N')} {φ : M →ₛₗ[σ] N}
    (h : ∀ u x, Ψ u (φ x) = φ' (u x)) : Submodule.span S (Set.range φ) = ⊤ := by
  obtain ⟨n, ξ, e, he⟩ := exists_sum_dual_eq_one S N'
  obtain ⟨m, η, f, hf⟩ := exists_sum_dual_eq_one R M
  refine Submodule.eq_top_iff'.2 fun y => ?_
  have key : ∀ (ζ : Module.Dual S N') (z : N'), ζ z • y ∈ Submodule.span S (Set.range φ) := by
    intro ζ z
    induction (hφ'.ge (Submodule.mem_top (x := z))) using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, rfl⟩ := hz
      have hx : x = ∑ j, (η j).smulRight x (f j) := by
        simp only [LinearMap.smulRight_apply, ← Finset.sum_smul, hf, one_smul]
      rw [hx, map_sum, map_sum, Finset.sum_smul]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [← h]
      exact (dual_smul_comm (ζ ∘ₗ Ψ ((η j).smulRight x)) (φ (f j)) y).symm ▸
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨f j, rfl⟩)
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, add_smul]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul, smul_assoc]; exact Submodule.smul_mem _ c ha
  rw [← one_smul S y, ← he, Finset.sum_smul]
  exact Submodule.sum_mem _ fun i _ => key _ _

end Lines

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, w} L}
  {A B : RootedGlobalChain.{u, w} L} {B₀ : RootedColourChain.{u, w} k H X}

section Step

variable {h : GlobalChain.Hom A.chain B.chain} {f : RootedCrossChain χ B B₀}
  {D : RootSet B₀.colourChain.chain.operation}
  {t : (f.chain.precomp h).RootRatio D →ₛₗ[(f.chain.precomp h).map.hom.toRingHom]
    B₀.rootModule D}
  {ra : A.rootModule ((f.chain.precomp h).cutAfter D) →ₛₗ[h.map.hom.toRingHom]
    B.rootModule (f.chain.cutAfter D)}

/-- The map before a run is determined by the one after it. -/
theorem rootStep_unique_before (hf : Function.Bijective f.chain.map.hom.toRingHom)
    (hra : Submodule.span B.chain.algebra (Set.range ra) = ⊤)
    {rb rb' : A.rootModule ((f.chain.precomp h).cutBefore D) →ₛₗ[h.map.hom.toRingHom]
      B.rootModule (f.chain.cutBefore D)}
    (hb : Submodule.span B.chain.algebra (Set.range rb) = ⊤)
    (hb' : Submodule.span B.chain.algebra (Set.range rb') = ⊤)
    (h₁ : IsStep f h D t rb ra) (h₂ : IsStep f h D t rb' ra) : rb = rb' := by
  have key : ∀ u, transfer hb ra u = transfer hb' ra u := fun u =>
    (bijective_crossRoot f hf D).1 ((h₁ u _ (transfer_apply hb ra u)).trans
      (h₂ u _ (transfer_apply hb' ra u)).symm)
  refine LinearMap.ext fun x => (bijective_applyₗ (S := B.chain.algebra)
    (N' := B.rootModule (f.chain.cutAfter D))).1
      (LinearMap.ext_on (span_range_transfer hb hra) ?_)
  rintro _ ⟨u, rfl⟩
  exact (transfer_apply hb ra u x).trans ((transfer_apply hb' ra u x).symm.trans
    (LinearMap.congr_fun (key u).symm (rb' x)))

/-- There is a map before a run for each one after it; it spans and respects the squares when that
one does. -/
theorem exists_rootStep_before (hχ : IsDetRatio χ)
    (hf : Function.Bijective f.chain.map.hom.toRingHom)
    (ht : Submodule.span B₀.colourChain.chain.algebra (Set.range t) = ⊤)
    (htsq : (f.chain.precomp h).RootSquaresTo t (B₀.square D) (χ (f.chain.precomp h) D))
    (hra : Submodule.span B.chain.algebra (Set.range ra) = ⊤)
    {ha : ((f.chain.precomp h).cutAfter D).1 ≤ (f.chain.cutAfter D).1.lift h.operation}
    (hrasq : ∀ x y, RootedGlobalChain.lineMap h ha (A.square _ x y) =
      B.square _ (ra x) (ra y))
    (hb : ((f.chain.precomp h).cutBefore D).1 ≤ (f.chain.cutBefore D).1.lift h.operation) :
    ∃ rb, IsStep f h D t rb ra ∧ Submodule.span B.chain.algebra (Set.range rb) = ⊤ ∧
      ∀ x y, RootedGlobalChain.lineMap h hb (A.square _ x y) = B.square _ (rb x) (rb y) := by
  have := LanglandsTheory.invertible_rootRatio f.chain D
  have hj := bijective_crossRoot f hf D
  let ε := RingEquiv.ofBijective f.chain.map.hom.toRingHom hf
  obtain ⟨r, hr, -⟩ := existsUnique_semilinear_extension (τ := ε.symm.toRingHom)
    (f.span_root D) (fun a => (ε.symm_apply_apply a).symm)
    (LinearMap.id : f.chain.RootRatio D →ₗ[B.chain.algebra] f.chain.RootRatio D)
  let Ψ : (f.chain.precomp h).RootRatio D →ₛₗ[h.map.hom.toRingHom] f.chain.RootRatio D :=
    compSemilinear (fun a => (ε.symm_apply_apply (h.map.hom a)).symm) r t
  have hΨ : Submodule.span B.chain.algebra (Set.range Ψ) = ⊤ :=
    span_range_compSemilinear _ r t
      (top_unique fun v _ => Submodule.subset_span ⟨f.root D v, hr v⟩) ht
  have hinv : ∀ u, f.root D (Ψ u) = t u := fun u => by
    obtain ⟨v, hv⟩ := hj.2 (t u)
    exact (congrArg (fun z => f.root D (r z)) hv.symm).trans
      ((congrArg (f.root D) (hr v)).trans hv)
  obtain ⟨rb, hrb, -⟩ := existsUnique_source_of_ratioMap ra hΨ
  have hs := span_range_source_of_ratioMap hra hrb
  refine ⟨rb, fun u U hU => ?_, hs, fun x y => ?_⟩
  · rw [show U = Ψ u from LinearMap.ext_on hs (by rintro _ ⟨x, rfl⟩; rw [hU, hrb])]
    exact hinv _
  obtain ⟨P, hP, hP'⟩ := LanglandsTheory.exists_productRatio f.chain D
  let lb := RootedGlobalChain.lineMap (A := B) (A' := A) h
    (D := (f.chain.precomp h).cutBefore D) (c := f.chain.cutBefore D) hb
  let la := RootedGlobalChain.lineMap (A := B) (A' := A) h
    (D := (f.chain.precomp h).cutAfter D) (c := f.chain.cutAfter D) ha
  let ev (z : B.lineModule (f.chain.cutBefore D)) :
      f.chain.RootRatio D ⊗[B.chain.algebra] f.chain.RootRatio D →ₗ[B.chain.algebra]
        B.lineModule (f.chain.cutAfter D) := LinearMap.applyₗ z ∘ₗ P
  have key : ev (lb (A.square _ x y)) = ev (B.square _ (rb x) (rb y)) := by
    refine tensor_ext_of_span hΨ hΨ fun u v => ?_
    obtain ⟨w', hw'⟩ := exists_isRatioProduct (f.chain.precomp h) D u v
    let W₀ : B.lineModule (f.chain.cutBefore D) →ₗ[B.chain.algebra]
        B.lineModule (f.chain.cutAfter D) :=
      transfer (RootedGlobalChain.span_range_lineMap h hb) la w'
    have hW₀ : ∀ z, W₀ (lb z) = la (w' z) := transfer_apply _ _ _
    have hW := hP' (Ψ u) (Ψ v)
    have e₁ : χ f.chain D (P (Ψ u ⊗ₜ Ψ v)) = χ f.chain D W₀ := by
      refine (f.root_square D _ _ _ hW).symm.trans ?_
      refine (congrArg (B₀.square D) (congrArg₂ (TensorProduct.tmul _) (hinv u) (hinv v))).trans ?_
      exact (htsq u v w' hw').trans (hχ.precomp f.chain h D w' W₀ hW₀)
    have e₂ : P (Ψ u ⊗ₜ Ψ v) = W₀ := (bijective_ratio f hf hχ D).1 e₁
    refine (LinearMap.congr_fun e₂ _).trans ((hW₀ _).trans ((congrArg la (hw' x y)).trans
      ((hrasq _ _).trans ?_)))
    rw [← hrb, ← hrb]
    exact (hW _ _).symm
  refine (bijective_applyₗ (S := B.chain.algebra)
    (N' := B.lineModule (f.chain.cutAfter D))).1 (LinearMap.ext fun w => ?_)
  obtain ⟨s, rfl⟩ := hP w
  exact LinearMap.congr_fun key s

end Step

variable {y : RootedCrossChain χ B B₀} {D : RootSet B₀.colourChain.chain.operation}

/-- Maps of chains with roots agree when their chains, their last roots and their composites to
the disc do. -/
theorem rootedHom_eq_of_last [IsIso y.chain.map] (hχ : IsDetRatio χ)
    (hcut : ∀ c, c = y.chain.cutBefore D ∨ c = y.chain.cutAfter D) {g g' : A ⟶ B}
    (hg : RootedGlobalChain.Hom.chain g = RootedGlobalChain.Hom.chain g')
    (hr : ∀ {E} h h' (x : A.rootModule E),
      RootedGlobalChain.Hom.rootMap g (c := y.chain.cutAfter D) h x =
        RootedGlobalChain.Hom.rootMap g' h' x)
    (hy : y.precomp g hχ = y.precomp g' hχ) : g = g' := by
  obtain ⟨h, r, hp⟩ := g
  obtain ⟨h', r', hp'⟩ := g'
  change h = h' at hg
  subst hg
  let g : RootedGlobalChain.Hom A B := ⟨h, r, hp⟩
  let g' : RootedGlobalChain.Hom A B := ⟨h, r', hp'⟩
  refine RootedGlobalChain.Hom.ext' rfl fun {E c} e _ => AddMonoidHom.ext fun x => ?_
  change g.rootMap e x = g'.rootMap e x
  have eb := cutBefore_precomp y.chain h D
  have ea := cutAfter_precomp y.chain h D
  rcases hcut c with rfl | rfl
  swap
  · exact hr e e x
  have ha : g.rootMap ea = g'.rootMap ea := LinearMap.ext fun z => hr ea ea z
  have h₁ : IsStep y h D (y.precompRoot g D) (g.rootMap eb) (g.rootMap ea) :=
    fun u U hU => congrArg (y.root D) (transfer_eq _ _ hU).symm
  have h₂ : IsStep y h D (y.precompRoot g D) (g'.rootMap eb) (g.rootMap ea) :=
    fun u U hU => (congrArg (y.root D) (transfer_eq _ _
      (fun z => (hU z).trans (LinearMap.congr_fun ha (u z)))).symm).trans
        (crossRoot_eq_of_eq hy D u u fun _ _ _ => rfl).symm
  have hrb := rootStep_unique_before (bijective_toRingHom_of_isIso _) (g.span_range_rootMap ea)
    (g.span_range_rootMap eb) (g'.span_range_rootMap eb) h₁ h₂
  obtain rfl : E = (y.chain.precomp h).cutBefore D := e.trans eb.symm
  exact LinearMap.congr_fun hrb x

/-- **A map of chains through which one chain with roots maps to the disc of another has one lift
to the roots** for every map of the last roots. -/
theorem existsUnique_rootedHom_of_last (hχ : IsDetRatio χ) (y : RootedCrossChain χ B B₀)
    (x : RootedCrossChain χ A B₀) [IsIso y.chain.map] (f : GlobalChain.Hom A.chain B.chain)
    (hf : y.chain.precomp f = x.chain) {D : RootSet B₀.colourChain.chain.operation}
    (hD : ∀ E, E = D) {b c : GlobalCut B.chain.operation} (hb : y.chain.cutBefore D = b)
    (hc : y.chain.cutAfter D = c) (hcut : ∀ d, d = b ∨ d = c) (hne : b ≠ c)
    {c₀ : GlobalCut A.chain.operation} (hc₀ : c₀ = c.lift f.operation)
    (r : A.rootPoint c₀ ⟶ B.rootPoint c)
    (hr : r.point = GlobalChain.cutMap f (congrArg Subtype.val hc₀).le) :
    ∃! g : A ⟶ B, RootedGlobalChain.Hom.chain g = f ∧
      (∀ h, RootedGlobalChain.Hom.root g h = r) ∧ y.precomp g hχ = x := by
  classical
  subst hb hc hc₀
  obtain ⟨xc, t, hts, htsq, htm⟩ := x
  dsimp only at hf
  subst hf
  have hy : Function.Bijective y.chain.map.hom.toRingHom := bijective_toRingHom_of_isIso _
  have eb := cutBefore_precomp y.chain f D
  have ea := cutAfter_precomp y.chain f D
  let r₀ : A.rootModule ((y.chain.cutAfter D).lift f.operation) →ₛₗ[f.map.hom.toRingHom]
      B.rootModule (y.chain.cutAfter D) :=
    { toFun := r.root
      map_add' := map_add r.root
      map_smul' := fun a z => (r.root_smul a z).trans (by rw [hr]; rfl) }
  have key : ∀ {E} (e : E = (y.chain.cutAfter D).lift f.operation),
      Submodule.span B.chain.algebra (Set.range (r₀.comp (A.rootCast e))) = ⊤ ∧
        ∀ u v, RootedGlobalChain.lineMap f (congrArg Subtype.val e).le (A.square E u v) =
          B.square (y.chain.cutAfter D) (r₀ (A.rootCast e u)) (r₀ (A.rootCast e v)) := by
    rintro _ rfl
    refine ⟨r.span_range_root, fun u v => Eq.trans ?_ (r.map_square u v)⟩
    rw [hr]
    rfl
  obtain ⟨rb, hrb, hrbsp, hrbsq⟩ := exists_rootStep_before (f := y) (t := t D)
    (ra := r₀.comp (A.rootCast ea)) hχ hy (hts D) (htsq D) (key ea).1
    (ha := (congrArg Subtype.val ea).le) (key ea).2 (congrArg Subtype.val eb).le
  let R : RootFamily A B f := fun {E c} e =>
    if hc : c = y.chain.cutAfter D then
      (B.rootCast hc.symm).comp (r₀.comp
        (A.rootCast (e.trans (congrArg (GlobalCut.lift f.operation) hc))))
    else
      (B.rootCast ((hcut c).resolve_right hc).symm).comp (rb.comp (A.rootCast (e.trans
        ((congrArg (GlobalCut.lift f.operation) ((hcut c).resolve_right hc)).trans eb.symm))))
  have hR₀ : ∀ {E} (e : E = (y.chain.cutAfter D).lift f.operation),
      R e = r₀.comp (A.rootCast e) := fun e => dif_pos rfl
  have hR₁ : ∀ {E} (e : E = (y.chain.cutBefore D).lift f.operation),
      R e = rb.comp (A.rootCast (e.trans eb.symm)) := fun e => dif_neg hne
  have hR : ∀ c, IsRootMap f R c := by
    have hm : ∀ {E c} (e : E = c.lift f.operation) {m m' : A.rootModule E →ₛₗ[f.map.hom.toRingHom]
        B.rootModule c}, m = m' → (Submodule.span B.chain.algebra (Set.range m') = ⊤ ∧
          ∀ u v, RootedGlobalChain.lineMap f (congrArg Subtype.val e).le (A.square E u v) =
            B.square c (m' u) (m' v)) → (Submodule.span B.chain.algebra (Set.range m) = ⊤ ∧
          ∀ u v, RootedGlobalChain.lineMap f (congrArg Subtype.val e).le (A.square E u v) =
            B.square c (m u) (m v)) := by
      rintro E c e m _ rfl h
      exact h
    intro c E e
    rcases hcut c with rfl | rfl
    · obtain rfl : E = (y.chain.precomp f).cutBefore D := e.trans eb.symm
      exact hm e (hR₁ e) ⟨hrbsp, hrbsq⟩
    · exact hm e (hR₀ e) (key e)
  let g : A ⟶ B := homOfRootFamily f R hR
  have hg : ∀ h, RootedGlobalChain.Hom.root g h = r := fun h => SquareRootPoint.Hom.ext hr.symm
    (AddMonoidHom.ext fun z => LinearMap.congr_fun (hR₀ h) z)
  have hy' : y.precomp g hχ = ⟨y.chain.precomp f, t, hts, htsq, htm, hχ⟩ := by
    refine RootedCrossChain.ext' rfl fun E u u' hu => ?_
    obtain rfl := hD E
    rw [show u' = u from LinearMap.ext fun x => hu rfl rfl x]
    refine hrb u _ fun z => ?_
    have h := y.chain.transferRatio_apply g E u z
    exact (congrArg _ (LinearMap.congr_fun (hR₁ eb) z).symm).trans
      (h.trans (LinearMap.congr_fun (hR₀ ea) (u z)))
  refine ⟨g, ⟨rfl, hg, hy'⟩, fun g' ⟨h₁, h₂, h₃⟩ =>
    rootedHom_eq_of_last (y := y) (D := D) hχ hcut h₁ (fun {E} h h' z => ?_) (h₃.trans hy'.symm)⟩
  obtain rfl : E = (y.chain.cutAfter D).lift f.operation := h'
  exact congrArg (fun m : A.rootPoint _ ⟶ B.rootPoint _ => m.root z)
    ((h₂ h).trans (hg rfl).symm)

end SatakeTheory.HeckeSlices

end
