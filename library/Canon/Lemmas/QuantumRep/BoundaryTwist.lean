/-
The quantum representation in operator form: isotopies that move the boundary, twists along
the boundary, and the mapping classes that respect the colours of the marked points.
-/
import Canon.Lemmas.QuantumRep.InducedAlgebra
import Canon.Lemmas.QuantumRep.PointBand
import Canon.Lemmas.Surface.MappingClassExamples
import Canon.Lemmas.Surface.StandardHalfTurnClass

/-!
# Twists along the boundary, and the classes respecting the colours

The quantum representation of a mapping class `φ` of a coloured marked surface is the
automorphism of the operator space induced by `φ` (`QuantumRep.IsInducedBy`); it exists when
all representatives of `φ` preserve the colours of the marked points
(`QuantumRep.PreservesColours`).  This file shows which classes these are when the set of
marked points is totally disconnected, and computes the induced automorphism on classes that
become trivial when the boundary is allowed to move.  The results are stated for any
automorphism induced by the class, so they apply to the quantum representation.

## Main results

* `QuantumRep.IsInducedBy.eq_of_smoothIsotopicThrough_inf`: two diffeomorphisms joined by a
  smooth isotopy through orientation-preserving diffeomorphisms preserving the marked points,
  which need not fix the boundary, induce the same automorphism.  In the theory, twists along
  boundary circles act by scalars.
* `QuantumRep.IsInducedBy.eq_one_of_spin_intCast`: on the annulus with marked points on its
  middle circle, the spin by a whole number of turns, a class of infinite order, induces the
  identity.
* `QuantumRep.IsInducedBy.pow_eq_one_of_spin_one_div`: there the `n`-th power of the
  automorphism induced by the spin by one `n`-th of a turn is the identity.
* `QuantumRep.preservesColours_mk_of_isTotallyDisconnected`: when the set of marked points is
  totally disconnected, as a finite set is, a class respects the colours as soon as one of its
  representatives does.
* `QuantumRep.not_preservesColours_mk_spin_one_div`: the class of the spin by one `n`-th of a
  turn does not respect a colouring that tells two neighbouring marked points apart.
* `QuantumRep.IsInducedBy.mk_empty_eq_zero_of_peripheralValue_ne`: a mapping class that moves a
  marked point to one whose colour has another scalar induces no automorphism of the operator
  space, unless the class of the empty link vanishes there.
* `QuantumRep.mk_empty_eq_zero_of_isInducedBy_standardRot`: the case of the half turn of the
  standard surface of genus `g`, with a point and its image marked.
-/

open Set Function
open scoped Manifold ContDiff

namespace QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {o : Manifold.Orientation I S} {P : Set S} {A : ℂˣ}
  {c : ConnectedComponents (I.boundary S) → ℕ} {d : S → ℕ}

/-! ### The classes respecting the colours -/

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- The trivial class respects the colours as soon as some class does. -/
theorem PreservesColours.one {φ : Surface.Mod o P} (hφ : PreservesColours d φ) :
    PreservesColours d (1 : Surface.Mod o P) := by
  have h := hφ.mul hφ.inv
  rwa [mul_inv_cancel] at h

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- The powers of a class respecting the colours respect the colours. -/
theorem PreservesColours.pow {φ : Surface.Mod o P} (hφ : PreservesColours d φ) :
    ∀ n : ℕ, PreservesColours d (φ ^ n)
  | 0 => by
    rw [pow_zero]
    exact hφ.one
  | n + 1 => by
    rw [pow_succ]
    exact (PreservesColours.pow hφ n).mul hφ

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- When the set of marked points is totally disconnected, a mapping class respects the colours
as soon as one of its representatives does: an isotopy through diffeomorphisms preserving the
marked points does not move them. -/
theorem preservesColours_mk_of_isTotallyDisconnected (hP : IsTotallyDisconnected P)
    (f : Surface.diffeoGroup o P) (hf : ∀ p ∈ P, d ((f : S ≃ₜ S) p) = d p) :
    PreservesColours d (QuotientGroup.mk f : Surface.Mod o P) := by
  intro g hg p hp
  have hiso : Surface.SmoothIsotopicThrough I (Surface.diffeoGroup o P) (g : S ≃ₜ S) f :=
    Surface.Mod.mk_eq_mk_iff.1 hg
  rw [Surface.PlaneTranslation.apply_eq_of_smoothIsotopicThrough hP inf_le_right hiso hp]
  exact hf p hp

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- A mapping class with a representative that moves a marked point to one of another colour
does not respect the colours. -/
theorem not_preservesColours_mk (f : Surface.diffeoGroup o P) {p : S} (hp : p ∈ P)
    (h : d ((f : S ≃ₜ S) p) ≠ d p) :
    ¬PreservesColours d (QuotientGroup.mk f : Surface.Mod o P) :=
  fun hpc => h (hpc f rfl p hp)

/-- A finite subset of a space whose points are closed is totally disconnected. -/
theorem _root_.Set.Finite.isTotallyDisconnected {X : Type*} [TopologicalSpace X] [T1Space X]
    {P : Set X} (hP : P.Finite) : IsTotallyDisconnected P := by
  intro t ht htc
  by_contra hne
  exact htc.infinite_of_nontrivial (Set.not_subsingleton_iff.1 hne) (hP.subset ht)

omit [FiniteDimensional ℝ E] in
/-- With finitely many marked points on a surface whose points are closed, the trivial mapping
class respects the colours, whatever they are. -/
theorem preservesColours_one_of_finite (hP : P.Finite) (d : S → ℕ) :
    PreservesColours d (1 : Surface.Mod o P) :=
  preservesColours_mk_of_isTotallyDisconnected hP.isTotallyDisconnected 1
    fun _ _ => rfl

/-! ### Powers -/

/-- The powers of a mapping class induce the powers of the automorphism that it induces. -/
theorem IsInducedBy.pow {φ : Surface.Mod o P}
    {T : OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d} (hT : IsInducedBy φ T)
    (h1 : PreservesColours d (1 : Surface.Mod o P)) : ∀ n : ℕ, IsInducedBy (φ ^ n) (T ^ n)
  | 0 => by
    rw [pow_zero, pow_zero]
    exact isInducedBy_one h1
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact (IsInducedBy.pow hT h1 n).mul hT

/-! ### Isotopies that move the boundary -/

/-- Two diffeomorphisms of the marked surface that are joined by a smooth isotopy through
orientation-preserving diffeomorphisms preserving the marked points induce the same
homomorphism of the skein module of the thickened punctured surface.  The stages of the isotopy
need not fix the boundary. -/
theorem skeinMap_eq_of_smoothIsotopicThrough_inf {f g : S ≃ₜ S}
    (hf : f ∈ Surface.diffeoGroup o P) (hg : g ∈ Surface.diffeoGroup o P)
    (h : Surface.SmoothIsotopicThrough I
      (Surface.orientationPreserving o ⊓ Homeomorph.preserving P) f g) (A : ℂˣ) :
    Skein.SkeinModule.map (Skein.thickenedOrientation (o.restrictOpens (punctured P)))
        (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A
        (thickenedHomeo f hf.2) =
      Skein.SkeinModule.map (Skein.thickenedOrientation (o.restrictOpens (punctured P)))
        (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A
        (thickenedHomeo g hg.2) := by
  obtain ⟨F, hF, hs, rfl, rfl⟩ := h
  exact Skein.SkeinModule.map_eq_of_family
    (G := fun u => (thickenedHomeo (F u) (hF u).2 : punctured P × ℝ → punctured P × ℝ))
    (contMDiff_thickenedHomeo_family F (fun t => (hF t).2) hs)
    (fun u _ => (thickenedHomeo (F u) (hF u).2).injective)
    (fun u _ => preserves_thickenedHomeo o (F u) (hF u).2 (hF u).1.1 (hF u).1.2.2)

/-- **Isotopies that move the boundary.**  Let `f` and `g` be diffeomorphisms of the marked
surface, representing classes `φ` and `ψ` that induce the automorphisms `T` and `T'` of the
operator space.  If `f` and `g` are joined by a smooth isotopy through orientation-preserving
diffeomorphisms preserving the marked points, whose stages need not fix the boundary, then
`T = T'`, although `φ` and `ψ` may differ: they differ by twists along the boundary, which act
on the space of the theory by scalars. -/
theorem IsInducedBy.eq_of_smoothIsotopicThrough_inf {φ ψ : Surface.Mod o P}
    {T T' : OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d} (hT : IsInducedBy φ T)
    (hT' : IsInducedBy ψ T') (f g : Surface.diffeoGroup o P)
    (hf : (QuotientGroup.mk f : Surface.Mod o P) = φ)
    (hg : (QuotientGroup.mk g : Surface.Mod o P) = ψ)
    (h : Surface.SmoothIsotopicThrough I
      (Surface.orientationPreserving o ⊓ Homeomorph.preserving P) (f : S ≃ₜ S) g) :
    T = T' := by
  refine linearEquiv_operatorSpace_ext fun L => ?_
  obtain ⟨L', hL'⟩ := exists_shadow_eq_image f.2 L
  obtain ⟨L'', hL''⟩ := exists_shadow_eq_image g.2 L
  rw [hT f hf L L' hL', hT' g hg L L'' hL'']
  have h1 := skeinMap_mk f.2 A hL'
  have h2 := skeinMap_mk g.2 A hL''
  rw [skeinMap_eq_of_smoothIsotopicThrough_inf f.2 g.2 h A, h2] at h1
  change Submodule.Quotient.mk (Skein.SkeinModule.mk _ ℂ A L') =
    Submodule.Quotient.mk (Skein.SkeinModule.mk _ ℂ A L'')
  rw [h1]

/-- A diffeomorphism of the marked surface that is joined to the identity by a smooth isotopy
through orientation-preserving diffeomorphisms preserving the marked points, whose stages need
not fix the boundary, induces the identity of the operator space. -/
theorem IsInducedBy.eq_one_of_smoothIsotopicThrough_inf {φ : Surface.Mod o P}
    {T : OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d} (hT : IsInducedBy φ T)
    (h1 : PreservesColours d (1 : Surface.Mod o P)) (f : Surface.diffeoGroup o P)
    (hf : (QuotientGroup.mk f : Surface.Mod o P) = φ)
    (h : Surface.SmoothIsotopicThrough I
      (Surface.orientationPreserving o ⊓ Homeomorph.preserving P) (f : S ≃ₜ S) 1) :
    T = 1 :=
  hT.eq_of_smoothIsotopicThrough_inf (isInducedBy_one h1) f 1 hf rfl h

/-! ### The annulus with marked points on its middle circle -/

section Annulus

open Surface.AnnulusSpin

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1))
  {A : ℂˣ}
  {c : ConnectedComponents (((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1)) → ℕ}
  {d : Circle × Icc (0 : ℝ) 1 → ℕ}

/-- A spin of the annulus by a whole number of turns fixes every marked point of the middle
circle. -/
theorem spin_intCast_apply_of_mem_marked {n : ℕ} (m : ℤ) {p : Circle × Icc (0 : ℝ) 1}
    (hp : p ∈ marked n) : spin m p = p := by
  rw [spin_apply]
  refine Prod.ext ?_ rfl
  change p.1 * Circle.exp (2 * Real.pi * m * bump p.2) = p.1
  have e : 2 * Real.pi * m * bump p.2 = m * (2 * Real.pi) := by
    rw [hp.2, bump_half]
    ring
  rw [e, Circle.exp_int_mul_two_pi, mul_one]

/-- On the annulus with `n ≥ 1` marked points on the middle circle, the mapping class of a spin
by a whole number of turns respects the colours of the marked points, whatever they are: each
of its representatives fixes every marked point. -/
theorem preservesColours_mk_spin_intCast {n : ℕ} (hn : n ≠ 0) (m : ℤ)
    (d : Circle × Icc (0 : ℝ) 1 → ℕ) (f : Surface.diffeoGroup o (marked n))
    (hf : (f : Circle × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1) = spin m) :
    PreservesColours d (QuotientGroup.mk f : Surface.Mod o (marked n)) := by
  refine preservesColours_mk_of_isTotallyDisconnected
    (finite_marked hn).isTotallyDisconnected f fun p hp => ?_
  rw [hf, spin_intCast_apply_of_mem_marked m hp]

/-- The spin by one `n`-th of a turn moves the marked point `(1, 1 / 2)` of the middle circle
to the next one, `(exp (2π i / n), 1 / 2)`. -/
theorem spin_one_div_apply_one (n : ℕ) :
    spin (1 / n) ((1 : Circle), (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1)) =
      (Circle.exp (2 * Real.pi / n), (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1)) := by
  rw [spin_apply]
  refine Prod.ext ?_ rfl
  change (1 : Circle) * Circle.exp (2 * Real.pi * (1 / n) * bump (1 / 2)) = _
  rw [bump_half, one_mul]
  congr 1
  ring

/-- On the annulus with `n` marked points on the middle circle, the mapping class of the spin
by one `n`-th of a turn does not respect a colouring that gives the marked point `(1, 1 / 2)`
and the next one, `(exp (2π i / n), 1 / 2)`, different colours. -/
theorem not_preservesColours_mk_spin_one_div {n : ℕ} {d : Circle × Icc (0 : ℝ) 1 → ℕ}
    (hd : d (Circle.exp (2 * Real.pi / n), (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1)) ≠
      d ((1 : Circle), (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1)))
    (f : Surface.diffeoGroup o (marked n))
    (hf : (f : Circle × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1) = spin (1 / n)) :
    ¬PreservesColours d (QuotientGroup.mk f : Surface.Mod o (marked n)) := by
  refine not_preservesColours_mk f (p := ((1 : Circle), ⟨1 / 2, by norm_num, by norm_num⟩))
    ⟨one_pow n, rfl⟩ ?_
  rw [hf, spin_one_div_apply_one]
  exact hd

/-- **Twists along the boundary act trivially.**  On the annulus with `n ≥ 1` marked points on
the middle circle, a spin by a whole number of turns, which is a product of twists along the
two boundary circles, induces the identity of the operator space: it is isotopic to the
identity through diffeomorphisms that fix the marked points and rotate the boundary circles. -/
theorem IsInducedBy.eq_one_of_spin_intCast {n : ℕ} (hn : n ≠ 0) (m : ℤ)
    {φ : Surface.Mod o (marked n)}
    {T : OperatorSpace o (marked n) A c d ≃ₗ[ℂ] OperatorSpace o (marked n) A c d}
    (hT : IsInducedBy φ T) (f : Surface.diffeoGroup o (marked n))
    (hf : (QuotientGroup.mk f : Surface.Mod o (marked n)) = φ)
    (hfs : (f : Circle × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1) = spin m) : T = 1 := by
  refine hT.eq_one_of_smoothIsotopicThrough_inf
    (preservesColours_one_of_finite (finite_marked hn) d) f hf ?_
  rw [hfs]
  exact smoothIsotopicThrough_spin_intCast o n m

/-- **A class of infinite order with an image of finite order.**  On the annulus with `n ≥ 1`
marked points on the middle circle, let the mapping class `φ` of the spin by one `n`-th of a
turn induce the automorphism `T` of the operator space, as it does when all marked points have
the same colour.  Then `T ^ n = 1`. -/
theorem IsInducedBy.pow_eq_one_of_spin_one_div {n : ℕ} (hn : n ≠ 0)
    {φ : Surface.Mod o (marked n)}
    {T : OperatorSpace o (marked n) A c d ≃ₗ[ℂ] OperatorSpace o (marked n) A c d}
    (hT : IsInducedBy φ T) (f : Surface.diffeoGroup o (marked n))
    (hf : (QuotientGroup.mk f : Surface.Mod o (marked n)) = φ)
    (hfs : (f : Circle × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1) = spin (1 / n)) :
    T ^ n = 1 := by
  have h1 := preservesColours_one_of_finite (o := o) (finite_marked hn) d
  refine (hT.pow h1 n).eq_one_of_smoothIsotopicThrough_inf h1 (f ^ n) ?_ ?_
  · rw [QuotientGroup.mk_pow, hf]
  · rw [SubgroupClass.coe_pow, hfs]
    exact smoothIsotopicThrough_spin_one_div_pow o hn

end Annulus

/-! ### Classes that move a colour -/

/-- **A band around a marked point is the scalar of its colour.**  Let `e` map the closed unit
disc of `ℂ` onto a closed disc of `S` whose centre `e 0` is a marked point and which contains no
other point of the closure of `P`.  If the framed link `L` has no point above this disc and `L'`
is `L` with the band of height `[-1, 1]` above the boundary circle of the disc, then in the
operator space the class of `L'` is the class of `L` times the scalar of the colour of `e 0`. -/
theorem OperatorSpace.mk_band_eq_smul
    {L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)} {e : ℂ → S} (he0 : e 0 ∈ P)
    (hec : ContinuousOn e (Metric.closedBall 0 1)) (hei : InjOn e (Metric.closedBall 0 1))
    (hcap : e '' Metric.closedBall 0 1 ∩ closure P = {e 0})
    (hL : Disjoint (shadow L) ((e '' Metric.closedBall 0 1) ×ˢ univ))
    (hL' : shadow L' = shadow L ∪ (e '' Metric.sphere 0 1) ×ˢ Icc (-1) 1) :
    OperatorSpace.mk o P A c d L' =
      peripheralValue (A : ℂ) (d (e 0)) • OperatorSpace.mk o P A c d L := by
  have hmem : Skein.SkeinModule.mk
        (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A L' -
      peripheralValue (A : ℂ) (d (e 0)) •
        Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A L ∈
      relations (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c d :=
    Submodule.mem_sup_right (Submodule.subset_span
      (Or.inl ⟨L, L', e, he0, hec, hei, hcap, hL, hL', rfl⟩))
  have h0 := (Submodule.Quotient.mk_eq_zero (relations
    (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c d)).2 hmem
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, sub_eq_zero] at h0
  exact h0

section Moving

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {o : Manifold.Orientation (𝓡 2) S} {P : Set S} {A : ℂˣ}
  {c : ConnectedComponents ((𝓡 2).boundary S) → ℕ} {d : S → ℕ}

/-- **A class that moves a colour induces nothing.**  Let `f` be a diffeomorphism of the marked
surface `(S, P)` that moves a marked point `p`, not a limit of other marked points, to a marked
point whose colour has another scalar than the colour of `p`.  If some linear automorphism of
the operator space is induced by the mapping class of `f`, then the class of the empty link,
the identity operator, is zero.  The band around `p` is the scalar of the colour of `p`, and it
would be sent to the band around `f p`, the scalar of the colour of `f p`. -/
theorem IsInducedBy.mk_empty_eq_zero_of_peripheralValue_ne {f : Surface.diffeoGroup o P}
    {p : S} (hp : p ∈ P) (hx : p ∉ closure (P \ {p}))
    (hne : peripheralValue (A : ℂ) (d ((f : S ≃ₜ S) p)) ≠ peripheralValue (A : ℂ) (d p))
    {T : OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d}
    (hT : IsInducedBy (QuotientGroup.mk f : Surface.Mod o P) T) :
    OperatorSpace.mk o P A c d ∅ = 0 := by
  obtain ⟨e, K, he0, hec, hei, hcap, hK⟩ := exists_framedLink_band_around_of_notMem_closure hx
  have hfP : (f : S ≃ₜ S) '' P = P := f.2.2
  have hempty : shadow (∅ : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)) = ∅ := by
    simp [shadow, Skein.FramedLink.coe_empty]
  have h0mem : e 0 ∈ e '' Metric.closedBall 0 1 :=
    ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  have hcapeq : e '' Metric.closedBall 0 1 ∩ closure P = {e 0} := by
    refine Subset.antisymm ?_ ?_
    · rw [he0]
      exact hcap
    · rintro _ rfl
      exact ⟨h0mem, subset_closure (he0 ▸ hp)⟩
  -- the band around `p`
  have h1 : OperatorSpace.mk o P A c d K =
      peripheralValue (A : ℂ) (d (e 0)) • OperatorSpace.mk o P A c d ∅ := by
    refine OperatorSpace.mk_band_eq_smul (he0 ▸ hp) hec hei hcapeq ?_ ?_
    · rw [hempty]
      exact empty_disjoint _
    · rw [hK, hempty, empty_union]
  -- its image, the band around `f p`
  obtain ⟨K', hK'⟩ := exists_shadow_eq_image f.2 K
  have h2 : OperatorSpace.mk o P A c d K' =
      peripheralValue (A : ℂ) (d ((f : S ≃ₜ S) (e 0))) • OperatorSpace.mk o P A c d ∅ := by
    refine OperatorSpace.mk_band_eq_smul (e := fun z => (f : S ≃ₜ S) (e z))
      (apply_mem_of_mem_diffeoGroup f (he0 ▸ hp))
      ((f : S ≃ₜ S).continuous.comp_continuousOn hec)
      ((f : S ≃ₜ S).injective.comp_injOn hei) ?_ ?_ ?_
    · rw [← image_closure_of_image_eq (f : S ≃ₜ S) hfP,
        show (fun z => (f : S ≃ₜ S) (e z)) '' Metric.closedBall 0 1 =
          (f : S ≃ₜ S) '' (e '' Metric.closedBall 0 1) from (image_image _ _ _).symm,
        ← image_inter (f : S ≃ₜ S).injective, hcapeq, image_singleton]
    · rw [hempty]
      exact empty_disjoint _
    · rw [hK', hK, hempty, empty_union, image_prodMap_id_prod, image_image]
  -- the induced automorphism
  have h3 : T (OperatorSpace.mk o P A c d K) = OperatorSpace.mk o P A c d K' :=
    hT f rfl K K' hK'
  have h4 : T (OperatorSpace.mk o P A c d ∅) = OperatorSpace.mk o P A c d ∅ :=
    hT f rfl ∅ ∅ (by rw [hempty, image_empty])
  rw [h1, map_smul, h4, h2, he0] at h3
  have h5 : (peripheralValue (A : ℂ) (d p) - peripheralValue (A : ℂ) (d ((f : S ≃ₜ S) p))) •
      OperatorSpace.mk o P A c d ∅ = 0 := by
    rw [sub_smul, h3, sub_self]
  rcases smul_eq_zero.1 h5 with h6 | h6
  · exact absurd (sub_eq_zero.1 h6).symm hne
  · exact h6

end Moving

/-! ### The half turn of the standard surface, with a point and its image marked -/

end QuantumRep

namespace Surface.Hyperelliptic

/-- The half turn `(x, y, z) ↦ (x, -y, -z)` of the standard surface of genus `g` moves some
point: it has finitely many fixed points on an infinite surface. -/
theorem exists_standardRot_ne (g : ℕ) : ∃ p : standard g, standardRot g p ≠ p := by
  have hfin : (Function.fixedPoints (standardRot g)).Finite := by
    rw [← range_fixedPoint]
    exact Set.finite_range _
  have : Infinite (standard g) := infinite_standard g
  exact hfin.exists_notMem

/-- The half turn of the standard surface is a diffeomorphism of the surface marked at a point
`p` and at its image: it exchanges the two marked points. -/
theorem standardRot_mem_diffeoGroup_pair (g : ℕ) (p : standard g) :
    standardRot g ∈ diffeoGroup (standardOrientation g) {p, standardRot g p} := by
  refine ⟨(standardRot_mem_diffeoGroup g).1, ?_⟩
  change standardRot g '' {p, standardRot g p} = {p, standardRot g p}
  rw [Set.image_pair, standardRot_standardRot, Set.pair_comm]

end Surface.Hyperelliptic

namespace QuantumRep

open Surface Surface.Hyperelliptic

/-- **The half turn exchanging two marked points of different colours.**  Mark a point `p` of
the standard surface of genus `g` and its image `q ≠ p` under the half turn, and give them
colours with different scalars.  If the mapping class of the half turn, which exchanges `p` and
`q`, induced a linear automorphism of the operator space, the class of the empty link would be
zero there. -/
theorem mk_empty_eq_zero_of_isInducedBy_standardRot (g : ℕ) {p : standard g}
    (hp : standardRot g p ≠ p) {A : ℂˣ}
    {c : ConnectedComponents ((𝓡 2).boundary (standard g)) → ℕ} {d : standard g → ℕ}
    (hne : peripheralValue (A : ℂ) (d (standardRot g p)) ≠ peripheralValue (A : ℂ) (d p))
    {T : OperatorSpace (standardOrientation g) {p, standardRot g p} A c d ≃ₗ[ℂ]
      OperatorSpace (standardOrientation g) {p, standardRot g p} A c d}
    (hT : IsInducedBy (QuotientGroup.mk ⟨standardRot g, standardRot_mem_diffeoGroup_pair g p⟩ :
      Surface.Mod (standardOrientation g) {p, standardRot g p}) T) :
    OperatorSpace.mk (standardOrientation g) {p, standardRot g p} A c d ∅ = 0 := by
  have hx : p ∉ closure (({p, standardRot g p} : Set (standard g)) \ {p}) := by
    intro h
    have h1 : ({p, standardRot g p} : Set (standard g)) \ {p} ⊆ {standardRot g p} := by
      rintro x ⟨rfl | hx, hx'⟩
      · exact absurd rfl hx'
      · exact hx
    have h2 := closure_mono h1 h
    rw [closure_singleton] at h2
    exact hp h2.symm
  exact IsInducedBy.mk_empty_eq_zero_of_peripheralValue_ne
    (f := ⟨standardRot g, standardRot_mem_diffeoGroup_pair g p⟩) (p := p)
    (Set.mem_insert _ _) hx hne hT

end QuantumRep
