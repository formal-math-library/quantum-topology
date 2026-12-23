/-
The skein algebra of a surface is a retract of the skein module of a marked surface.
-/
import Canon.Lemmas.Skein.MarkedClosed
import Canon.Lemmas.Skein.MarkedEnds
import Canon.Lemmas.Skein.ModuleLift

/-!
# Closed links in the skein module of a marked surface

A link of a marked surface that does not meet the boundary of the thickened surface has no
component with ends: it is a framed link of the thickened surface.  Isotopies and the skein
relations do not change whether a link meets the boundary, and between links that do not meet it
they are isotopies and skein relations of framed links.  Hence the skein module of the marked
surface retracts onto the skein algebra of the surface: the class of a link without ends goes to
its class as a framed link, the class of every other link to zero.

It follows that the map from the skein algebra of the surface to the skein module of the marked
surface is injective, and that its image meets the submodule spanned by the links with an arc
parallel to the boundary only in zero.

## Main statements

* `Skein.MarkedSkeinModule.exists_lift`: a function on links which respects isotopy and the
  skein relations induces a linear map on the skein module.
* `Skein.MarkedSkeinModule.exists_retraction`: the retraction onto the skein algebra of the
  surface.
* `Skein.MarkedSkeinModule.injective_of_forall_mk`: the skein algebra of the surface embeds, and
  its image meets `Skein.boundaryParallelSubmodule` in zero.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {B : Set F}

/-! ### Links that do not meet the boundary -/

/-- A framed link of the thickened surface does not meet its boundary. -/
theorem FramedLink.disjoint_boundary (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    Disjoint (K : Set (F × ℝ)) ((I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ)) := by
  obtain ⟨n, c, hc, hK⟩ := K.exists_bands
  have hK : (K : Set (F × ℝ)) = bandSet c := hK
  rw [hK, disjoint_left]
  exact fun q hq hb => ((I.prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint q).1
    (HalfPlaneBand.bandSet_subset_interior hc hq) hb

/-- A parametrised link of a marked surface which does not meet the boundary of the thickened
surface has no component with end points. -/
theorem IsMarkedLinkParam.eq_zero_of_disjoint_boundary {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} (h : IsMarkedLinkParam I B c a)
    (hd : Disjoint (bandSystemSet c a) ((I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ))) : m = 0 := by
  by_contra hm
  have hp : ((0 : ℝ), (0 : ℝ)) ∈ bandRect :=
    ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, zero_le_one⟩⟩
  exact disjoint_left.1 hd
    (HalfPlaneBand.arc_mem_bandSystemSet c a ⟨0, Nat.pos_of_ne_zero hm⟩ hp)
    ((h.1.2.2.2.2.1 _ _ hp).2 (Or.inl rfl))

/-- A link of a marked surface which does not meet the boundary of the thickened surface is
swept out by a family of pairwise disjoint embedded annuli: it is a framed link of the thickened
surface. -/
theorem IsMarkedLink.exists_isBandFamily_of_disjoint_boundary {L : Set (F × ℝ)}
    (h : IsMarkedLink I B L) (hd : Disjoint L ((I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ))) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ), IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b ∧ L = bandSet b := by
  obtain ⟨n, m, c, a, hP, rfl⟩ := h
  obtain rfl := hP.eq_zero_of_disjoint_boundary hd
  obtain rfl : a = Fin.elim0 := funext fun j => j.elim0
  exact ⟨n, c, hP.1.1, HalfPlaneBand.bandSystemSet_elim0_right c⟩

/-- Isotopic links of a marked surface meet the boundary of the thickened surface at the same
time. -/
theorem MarkedLink.IsotopicB.disjoint_boundary_iff {L L' : MarkedLink I B} (h : L.IsotopicB L') :
    Disjoint L.1 ((I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ)) ↔
      Disjoint L'.1 ((I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ)) := by
  obtain ⟨n, m, c, a, -, hP, h0, h1⟩ := h
  rw [h0, h1]
  have key : ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1,
      Disjoint (bandSystemSet (c u) (a u)) ((I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ)) →
        Disjoint (bandSystemSet (c u') (a u')) ((I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ)) := by
    intro u hu u' hu' hd
    obtain rfl := (hP u hu).eq_zero_of_disjoint_boundary hd
    rw [show a u' = Fin.elim0 from funext fun j => j.elim0,
      HalfPlaneBand.bandSystemSet_elim0_right, disjoint_left]
    exact fun q hq hb => ((I.prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint q).1
      (HalfPlaneBand.bandSet_subset_interior (hP u' hu').1.1 hq) hb
  exact ⟨key 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩,
    key 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩⟩

/-- An isotopy between two links of a marked surface which are framed links of the thickened
surface is an isotopy of bands of framed links. -/
theorem MarkedLink.IsotopicB.bandIsotopic {L L' : MarkedLink I B} (h : L.IsotopicB L')
    {K K' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} (hK : (K : Set (F × ℝ)) = L.1)
    (hK' : (K' : Set (F × ℝ)) = L'.1) : K.BandIsotopic K' := by
  obtain ⟨n, m, c, a, hsm, hP, h0, h1⟩ := h
  obtain rfl := (hP 0 ⟨le_rfl, zero_le_one⟩).eq_zero_of_disjoint_boundary
    (h0 ▸ hK ▸ K.disjoint_boundary)
  have ha : ∀ u, a u = Fin.elim0 := fun u => funext fun j => j.elim0
  refine ⟨n, c, hsm.1, fun u hu => (hP u hu).1.1, ?_, ?_⟩
  · rw [hK, h0, ha 0, HalfPlaneBand.bandSystemSet_elim0_right]
  · rw [hK', h1, ha 1, HalfPlaneBand.bandSystemSet_elim0_right]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F] {o : Manifold.Orientation I F}

/-- A skein triple of links of a marked surface which are framed links of the thickened surface
is a skein triple of framed links. -/
theorem MarkedLink.IsSkeinTriple.framedLink {Lp L0 Li : MarkedLink I B}
    (h : MarkedLink.IsSkeinTriple o Lp L0 Li) {Kp K0 Ki : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hp : (Kp : Set (F × ℝ)) = Lp.1) (h0 : (K0 : Set (F × ℝ)) = L0.1)
    (hi : (Ki : Set (F × ℝ)) = Li.1) :
    Skein.IsSkeinTriple (thickenedOrientation o) Kp K0 Ki := by
  obtain ⟨φ, hφ, ⟨n, m, c, a, hP, hL, hover, hunder⟩, h1, h2, h3, h4, h5⟩ := h
  obtain rfl := hP.eq_zero_of_disjoint_boundary (hL ▸ hp ▸ Kp.disjoint_boundary)
  obtain rfl : a = Fin.elim0 := funext fun j => j.elim0
  refine ⟨φ, hφ, ⟨n, c, hP.1.1, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp, hL, HalfPlaneBand.bandSystemSet_elim0_right]
  · rcases hover with h | ⟨j, -⟩
    · exact h
    · exact j.elim0
  · rcases hunder with h | ⟨j, -⟩
    · exact h
    · exact j.elim0
  · rw [hp]; exact h1
  · rw [h0]; exact h2
  · rw [hi]; exact h3
  · rw [hp, h0]; exact h4
  · rw [hp, hi]; exact h5

/-- A union with a trivial framed knot of links of a marked surface which are framed links of
the thickened surface is such a union of framed links. -/
theorem MarkedLink.IsTrivialUnion.framedLink {L L' : MarkedLink I B}
    (h : MarkedLink.IsTrivialUnion o L L') {K K' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hK : (K : Set (F × ℝ)) = L.1) (hK' : (K' : Set (F × ℝ)) = L'.1) :
    Skein.IsTrivialUnion (thickenedOrientation o) K K' := by
  obtain ⟨φ, hφ, hd, hL'⟩ := h
  exact ⟨φ, hφ, by rw [hK]; exact hd, by rw [hK, hK']; exact hL'⟩

/-! ### The retraction -/

namespace MarkedSkeinModule

variable (o) (R : Type*) [CommRing R] (A : Rˣ)

/-- A function on the links of a marked surface with values in an `R`-module which takes the
same value on isotopic links and satisfies the skein relation and the relation removing a
trivial framed knot induces a linear map on the skein module. -/
theorem exists_lift {N : Type*} [AddCommGroup N] [Module R N] (f : MarkedLink I B → N)
    (hiso : ∀ L L' : MarkedLink I B, L.IsotopicB L' → f L = f L')
    (hskein : ∀ Lp L0 Li : MarkedLink I B, MarkedLink.IsSkeinTriple o Lp L0 Li →
      f Lp = (A : R) • f L0 + ((A⁻¹ : Rˣ) : R) • f Li)
    (htriv : ∀ L L' : MarkedLink I B, MarkedLink.IsTrivialUnion o L L' →
      f L' = -((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • f L) :
    ∃ φ : MarkedSkeinModule o B R A →ₗ[R] N, ∀ L, φ (mk o R A L) = f L := by
  let g : (MarkedLinkClass I B →₀ R) →ₗ[R] N :=
    Finsupp.lsum R fun q : MarkedLinkClass I B =>
      LinearMap.toSpanSingleton R N (Quot.lift f hiso q)
  have hg : ∀ (L : MarkedLink I B) (r : R),
      g (Finsupp.single (MarkedLinkClass.mk L) r) = r • f L := by
    intro L r
    simp only [g, Finsupp.lsum_single]
    rfl
  have hker : Submodule.span R (markedSkeinRelators o B R A) ≤ LinearMap.ker g := by
    rw [Submodule.span_le]
    rintro x (⟨Lp, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩)
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hg, one_smul]
      rw [hskein Lp L0 Li h]
      abel
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_smul, hg, one_smul]
      rw [htriv L L' h, neg_smul]
      abel
  exact ⟨(Submodule.span R (markedSkeinRelators o B R A)).liftQ g hker,
    fun L => (hg L 1).trans (one_smul R (f L))⟩

open Classical in
/-- **The retraction onto the skein algebra of the surface.**  There is a linear map from the
skein module of the marked surface `(F, B)` to the skein algebra of `F` which sends the class
of a link that is a framed link of the thickened surface to the class of that framed link, and
the class of a link that meets the boundary of the thickened surface to zero. -/
theorem exists_retraction [T2Space F] (B : Set F) :
    ∃ ρ : MarkedSkeinModule o B R A →ₗ[R] SkeinAlgebra o R A,
      (∀ (L : MarkedLink I B) (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)),
        (K : Set (F × ℝ)) = L.1 →
          ρ (mk o R A L) = SkeinModule.mk (thickenedOrientation o) R A K) ∧
      ∀ L : MarkedLink I B, (L.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ)).Nonempty →
        ρ (mk o R A L) = 0 := by
  let g : MarkedLink I B → SkeinAlgebra o R A := fun L =>
    if hd : Disjoint L.1 ((I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ)) then
      SkeinModule.mk (thickenedOrientation o) R A
        ⟨L.1, L.2.exists_isBandFamily_of_disjoint_boundary hd⟩
    else 0
  have hg : ∀ (L : MarkedLink I B) (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)),
      (K : Set (F × ℝ)) = L.1 → g L = SkeinModule.mk (thickenedOrientation o) R A K := by
    intro L K hK
    have hd : Disjoint L.1 ((I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ)) := hK ▸ K.disjoint_boundary
    simp only [g, dif_pos hd]
    exact congrArg _ (FramedLink.ext hK.symm)
  have hg0 : ∀ L : MarkedLink I B,
      ¬ Disjoint L.1 ((I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ)) → g L = 0 := fun L hd => dif_neg hd
  have hex : ∀ L : MarkedLink I B, Disjoint L.1 ((I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ)) →
      ∃ K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ), (K : Set (F × ℝ)) = L.1 := fun L hd =>
    ⟨⟨L.1, L.2.exists_isBandFamily_of_disjoint_boundary hd⟩, rfl⟩
  have hiso : ∀ L L' : MarkedLink I B, L.IsotopicB L' → g L = g L' := by
    intro L L' h
    by_cases hd : Disjoint L.1 ((I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ))
    · obtain ⟨K, hK⟩ := hex L hd
      obtain ⟨K', hK'⟩ := hex L' (h.disjoint_boundary_iff.1 hd)
      rw [hg L K hK, hg L' K' hK']
      exact SkeinModule.mk_eq_of_isotopic _ _ _ (h.bandIsotopic hK hK').isotopic
    · rw [hg0 L hd, hg0 L' fun hd' => hd (h.disjoint_boundary_iff.2 hd')]
  have hskein : ∀ Lp L0 Li : MarkedLink I B, MarkedLink.IsSkeinTriple o Lp L0 Li →
      g Lp = (A : R) • g L0 + ((A⁻¹ : Rˣ) : R) • g Li := by
    intro Lp L0 Li h
    obtain ⟨e0, ei⟩ := h.inter_boundary_eq
    by_cases hd : Disjoint Lp.1 ((I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ))
    · obtain ⟨Kp, hKp⟩ := hex Lp hd
      obtain ⟨K0, hK0⟩ := hex L0 (by
        rw [disjoint_iff_inter_eq_empty, e0, ← disjoint_iff_inter_eq_empty]; exact hd)
      obtain ⟨Ki, hKi⟩ := hex Li (by
        rw [disjoint_iff_inter_eq_empty, ei, ← disjoint_iff_inter_eq_empty]; exact hd)
      rw [hg Lp Kp hKp, hg L0 K0 hK0, hg Li Ki hKi]
      exact SkeinModule.mk_skeinTriple _ _ _ (h.framedLink hKp hK0 hKi)
    · rw [hg0 Lp hd, hg0 L0 fun hd' => hd (by
          rw [disjoint_iff_inter_eq_empty, ← e0, ← disjoint_iff_inter_eq_empty]; exact hd'),
        hg0 Li fun hd' => hd (by
          rw [disjoint_iff_inter_eq_empty, ← ei, ← disjoint_iff_inter_eq_empty]; exact hd'),
        smul_zero, smul_zero, add_zero]
  have htriv : ∀ L L' : MarkedLink I B, MarkedLink.IsTrivialUnion o L L' →
      g L' = -((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • g L := by
    intro L L' h
    have e := h.inter_boundary_eq
    by_cases hd : Disjoint L.1 ((I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ))
    · obtain ⟨K, hK⟩ := hex L hd
      obtain ⟨K', hK'⟩ := hex L' (by
        rw [disjoint_iff_inter_eq_empty, e, ← disjoint_iff_inter_eq_empty]; exact hd)
      rw [hg L K hK, hg L' K' hK', neg_smul]
      exact SkeinModule.mk_trivialUnion _ _ _ (h.framedLink hK hK')
    · rw [hg0 L hd, hg0 L' fun hd' => hd (by
          rw [disjoint_iff_inter_eq_empty, ← e, ← disjoint_iff_inter_eq_empty]; exact hd'),
        smul_zero]
  obtain ⟨ρ, hρ⟩ := exists_lift o R A g hiso hskein htriv
  refine ⟨ρ, fun L K hK => (hρ L).trans (hg L K hK), fun L hL => (hρ L).trans (hg0 L ?_)⟩
  exact fun hd => hL.ne_empty (disjoint_iff_inter_eq_empty.1 hd)

/-- **The skein algebra of the surface embeds into the skein module of the marked surface.**
A linear map from the skein algebra of `F` to the skein module of `(F, B)` which sends the class
of every framed link of the thickened surface to its class as a link of `(F, B)` is injective,
and the only element that it sends into the submodule spanned by the links with an arc parallel
to the boundary is zero. -/
theorem injective_of_forall_mk [T2Space F] {f : SkeinAlgebra o R A →ₗ[R] MarkedSkeinModule o B R A}
    (hf : ∀ (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L : MarkedLink I B),
      (K : Set (F × ℝ)) = L.1 →
        f (SkeinModule.mk (thickenedOrientation o) R A K) = mk o R A L) :
    Function.Injective f ∧ ∀ x, f x ∈ boundaryParallelSubmodule o B R A → x = 0 := by
  obtain ⟨ρ, hρ, hρ0⟩ := exists_retraction o R A B
  have hid : ∀ x, ρ (f x) = x := by
    intro x
    refine SkeinModule.induction_on (thickenedOrientation o) R A (p := fun x => ρ (f x) = x) x
      (fun K => ?_) (fun x y hx hy => by rw [map_add, map_add, hx, hy])
      (fun r x hx => by rw [map_smul, map_smul, hx])
    exact (congrArg ρ (hf K ⟨K, K.isMarkedLink⟩ rfl)).trans (hρ _ K rfl)
  have hle : boundaryParallelSubmodule o B R A ≤ LinearMap.ker ρ := by
    refine Submodule.span_le.2 ?_
    rintro x ⟨L, hL, rfl⟩
    exact hρ0 L hL.inter_boundary_nonempty
  exact ⟨Function.LeftInverse.injective hid, fun x hx => (hid x).symm.trans (hle hx)⟩

end MarkedSkeinModule

end Skein
