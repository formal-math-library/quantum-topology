/-
Band germs modulo a lattice: isotopies of framed links of a quotient, checked upstairs.
-/
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.CoverBand

/-!
# Band germs modulo a lattice

Let `π : V → M` be a smooth map from a normed space to a manifold whose fibres are the cosets of
an additive subgroup `Γ` of `V` (`Skein.IsLatticeCover`), for instance the universal cover of a
thickened torus.  Framed links of `M` are images of families of bands modulo `Γ`
(`Skein.IsBandFamilyMod`).  This file shows that isotopies between such framed links can be
checked upstairs and on the core curves only.

## Main results

* `Skein.IsLatticeCover.isotopic_of_isBandGermMod`: a jointly smooth family `F u` of germs of
  bands modulo `Γ` (`Skein.IsBandGermMod`: the cores are embedded and pairwise disjoint modulo
  `Γ` and the derivative is injective along them), whose two ends are families of bands modulo
  `Γ`, gives isotopic framed links downstairs.
* `Skein.IsLatticeCover.isotopic_of_core_eq`: two families of bands modulo `Γ` with the same
  cores and period vectors give isotopic framed links as soon as no convex combination of the
  two transverse derivatives is tangent to the core; in particular when the velocity and the two
  transverse derivatives are linearly independent
  (`Skein.IsLatticeCover.isotopic_of_core_eq_of_linearIndependent`: an upright band laid flat),
  or when the bands leave the cores to the same side
  (`Skein.IsLatticeCover.isotopic_of_core_eq_of_pos`).
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The maps `b i : ℝ × ℝ → V` are germs of bands modulo the additive subgroup `Γ` of `V`: each
is smooth; shifting the first variable by `1` changes the value by an element of `Γ`; the
derivative is injective at the points of the cores `s ↦ b i (s, 0)`; and two points of cores
differ by an element of `Γ` only on the same core, at parameters differing by an integer.
Nothing is asked away from the cores. -/
def IsBandGermMod (Γ : AddSubgroup V) {n : ℕ} (b : Fin n → ℝ × ℝ → V) : Prop :=
  (∀ i, ContDiff ℝ ∞ (b i)) ∧
  (∀ i s t, b i (s + 1, t) - b i (s, t) ∈ Γ) ∧
  (∀ i s, Function.Injective (fderiv ℝ (b i) (s, 0))) ∧
  ∀ i j s s', b i (s, 0) - b j (s', 0) ∈ Γ → i = j ∧ ∃ k : ℤ, s' = s + k

/-- A family of bands modulo `Γ` is in particular a family of germs of bands modulo `Γ`. -/
theorem IsBandFamilyMod.isBandGermMod {Γ : AddSubgroup V} {n : ℕ} {b : Fin n → ℝ × ℝ → V}
    (hb : IsBandFamilyMod Γ b) : IsBandGermMod Γ b := by
  obtain ⟨h1, h2, h3, h4⟩ := hb
  refine ⟨h1, h2, fun i s => h3 i s 0 (by simp), fun i j s s' h => ?_⟩
  obtain ⟨hij, -, hk⟩ := h4 i j s 0 s' 0 (by simp) (by simp) h
  exact ⟨hij, hk⟩

/-- A family of germs of bands modulo `Γ` in `V` is carried by a map `π` with fibres the cosets
of `Γ` to a family of germs of bands in `M`. -/
theorem IsLatticeCover.isBandGerm {π : V → M} {Γ : AddSubgroup V} (hπ : IsLatticeCover I π Γ)
    {n : ℕ} {b : Fin n → ℝ × ℝ → V} (hb : IsBandGermMod Γ b) :
    IsBandGerm I fun i p => π (b i p) := by
  obtain ⟨hsm, hder, hint, hfib⟩ := hπ
  obtain ⟨h1, h2, h3, h4⟩ := hb
  refine ⟨fun i => hsm.comp (h1 i).contMDiff, fun i s t => (hfib _ _).2 (h2 i s t),
    fun i s => ?_, fun i j s s' h => h4 i j s s' ((hfib _ _).1 h), fun i s => hint _⟩
  have hb' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) (b i) (s, 0) :=
    (h1 i).contMDiff.mdifferentiableAt (by simp)
  have hπ' : MDifferentiableAt 𝓘(ℝ, V) I π (b i (s, 0)) := hsm.mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p => π (b i p)) (s, 0) =
      (mfderiv 𝓘(ℝ, V) I π (b i (s, 0))).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) (b i) (s, 0)) :=
    mfderiv_comp (s, 0) hπ' hb'
  rw [hcomp]
  refine (hder _).comp ?_
  rw [mfderiv_eq_fderiv]
  exact h3 i s

variable [IsManifold I ∞ M] [T2Space M]

/-- **Isotopy from a family of band germs upstairs.**  Let `π : V → M` have the cosets of `Γ` as
fibres and let `F u` be a jointly smooth family of maps of the strip into `V` which are germs of
bands modulo `Γ` for every `u ∈ [0, 1]`, the two ends `F 0` and `F 1` being families of bands
modulo `Γ`.  Then the framed links of `M` which are the images of the sets swept out by `F 0`
and by `F 1` are isotopic.  Nothing is asked of `F u`, `0 < u < 1`, away from the cores. -/
theorem IsLatticeCover.isotopic_of_isBandGermMod {π : V → M} {Γ : AddSubgroup V}
    (hπ : IsLatticeCover I π Γ) {n : ℕ} {F : ℝ → Fin n → ℝ × ℝ → V}
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => F p.1 i p.2)
    (hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGermMod Γ (F u))
    (h0 : IsBandFamilyMod Γ (F 0)) (h1 : IsBandFamilyMod Γ (F 1)) {L L' : FramedLink I M}
    (hL : (L : Set M) = π '' bandSet (F 0)) (hL' : (L' : Set M) = π '' bandSet (F 1)) :
    L.IsotopicB L' :=
  FramedLink.isotopic_of_isBandGerm_family (Φ := fun u i p => π (F u i p))
    (fun i => hπ.1.comp (hF i).contMDiff) (fun u hu => hπ.isBandGerm (hgerm u hu))
    (hπ.isBandFamily h0) (hπ.isBandFamily h1) (hL.trans (bandSet_comp π _).symm)
    (hL'.trans (bandSet_comp π _).symm)

/-- **Turning bands about their cores, upstairs.**  Let `π : V → M` have the cosets of `Γ` as
fibres, and let `b` and `b'` be two families of bands modulo `Γ` with the same core curves and
the same period vectors.  Suppose that along each core no convex combination of the two
transverse derivatives is a multiple of the velocity of the core (for instance the velocity and
the two transverse derivatives are linearly independent, as when an upright band is laid flat).
Then the framed links of `M` which are the images of the sets swept out by `b` and by `b'` are
isotopic: the straight-line homotopy from `b` to `b'` is a family of band germs modulo `Γ`. -/
theorem IsLatticeCover.isotopic_of_core_eq {π : V → M} {Γ : AddSubgroup V}
    (hπ : IsLatticeCover I π Γ) {n : ℕ} {b b' : Fin n → ℝ × ℝ → V}
    (hb : IsBandFamilyMod Γ b) (hb' : IsBandFamilyMod Γ b')
    (hper : ∀ i s t, b' i (s + 1, t) - b' i (s, t) = b i (s + 1, t) - b i (s, t))
    (hcore : ∀ i s, b' i (s, 0) = b i (s, 0))
    (hside : ∀ i s, ∀ u ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ,
      x • fderiv ℝ (b i) (s, 0) (1, 0) + y • ((1 - u) • fderiv ℝ (b i) (s, 0) (0, 1) +
        u • fderiv ℝ (b' i) (s, 0) (0, 1)) = 0 → y = 0)
    {L L' : FramedLink I M} (hL : (L : Set M) = π '' bandSet b)
    (hL' : (L' : Set M) = π '' bandSet b') : L.IsotopicB L' := by
  set Φ : ℝ → Fin n → ℝ × ℝ → V := fun u i p => (1 - u) • b i p + u • b' i p with hΦdef
  have hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2 := fun i =>
    ((contDiff_const.sub contDiff_fst).smul ((hb.1 i).comp contDiff_snd)).add
      (contDiff_fst.smul ((hb'.1 i).comp contDiff_snd))
  have h0 : Φ 0 = b := by
    funext i p
    simp [hΦdef]
  have h1 : Φ 1 = b' := by
    funext i p
    simp [hΦdef]
  -- the velocities of the cores agree
  have hvel : ∀ i s, fderiv ℝ (b' i) (s, 0) (1, 0) = fderiv ℝ (b i) (s, 0) (1, 0) := by
    intro i s
    have hline : HasDerivAt (fun r : ℝ => ((r, (0 : ℝ)) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
    have d1 : HasDerivAt (fun r : ℝ => b' i (r, 0)) (fderiv ℝ (b' i) (s, 0) (1, 0)) s :=
      (((hb'.1 i).differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt s hline
    have d2 : HasDerivAt (fun r : ℝ => b i (r, 0)) (fderiv ℝ (b i) (s, 0) (1, 0)) s :=
      (((hb.1 i).differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt s hline
    have e : (fun r : ℝ => b' i (r, 0)) = fun r : ℝ => b i (r, 0) := funext fun r => hcore i r
    rw [e] at d1
    exact d1.unique d2
  have hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGermMod Γ (Φ u) := by
    intro u hu
    refine ⟨fun i => ?_, fun i s t => ?_, fun i s => ?_, fun i j s s' h => ?_⟩
    · exact ((hb.1 i).const_smul (1 - u)).add ((hb'.1 i).const_smul u)
    · have e : Φ u i (s + 1, t) - Φ u i (s, t) = b i (s + 1, t) - b i (s, t) := by
        have e1 : Φ u i (s + 1, t) - Φ u i (s, t) = (1 - u) • (b i (s + 1, t) - b i (s, t)) +
            u • (b' i (s + 1, t) - b' i (s, t)) := by
          simp only [hΦdef]
          module
        rw [e1, hper]
        module
      rw [e]
      exact hb.2.1 i s t
    · have hd : HasFDerivAt (Φ u i)
          ((1 - u) • fderiv ℝ (b i) (s, 0) + u • fderiv ℝ (b' i) (s, 0)) (s, 0) :=
        ((((hb.1 i).differentiable (by simp)).differentiableAt.hasFDerivAt).const_smul
          (1 - u)).add
          ((((hb'.1 i).differentiable (by simp)).differentiableAt.hasFDerivAt).const_smul u)
      rw [hd.fderiv]
      have hinj := hb.2.2.1 i s 0 (by simp)
      rw [injective_iff_map_eq_zero]
      rintro ⟨x, y⟩ hxy
      have hxy' : ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
        simp
      rw [hxy'] at hxy
      simp only [add_apply, smul_apply, map_add, map_smul, hvel] at hxy
      have hy : y = 0 := by
        refine hside i s u hu x y ?_
        rw [← hxy]
        module
      rw [hy] at hxy
      have hx0 : fderiv ℝ (b i) (s, 0) ((x, 0) : ℝ × ℝ) = 0 := by
        have e2 : ((x, 0) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) := by simp
        rw [e2, map_smul, ← hxy]
        module
      have hz := hinj (a₂ := 0) (by rw [hx0, map_zero])
      rw [Prod.mk_eq_zero] at hz
      rw [hz.1, hy]
      rfl
    · have e1 : Φ u i (s, 0) = b i (s, 0) := by
        simp only [hΦdef, hcore]
        module
      have e2 : Φ u j (s', 0) = b j (s', 0) := by
        simp only [hΦdef, hcore]
        module
      rw [e1, e2] at h
      obtain ⟨hij, -, hk⟩ := hb.2.2.2 i j s 0 s' 0 (by simp) (by simp) h
      exact ⟨hij, hk⟩
  refine hπ.isotopic_of_isBandGermMod hΦ hgerm ?_ ?_ ?_ ?_
  · rw [h0]
    exact hb
  · rw [h1]
    exact hb'
  · rw [h0]
    exact hL
  · rw [h1]
    exact hL'

/-- Turning bands about their cores, upstairs, when along each core the velocity and the two
transverse derivatives are linearly independent: an upright band and a flat band with the same
core curves and period vectors sweep out isotopic framed links downstairs. -/
theorem IsLatticeCover.isotopic_of_core_eq_of_linearIndependent {π : V → M}
    {Γ : AddSubgroup V} (hπ : IsLatticeCover I π Γ) {n : ℕ} {b b' : Fin n → ℝ × ℝ → V}
    (hb : IsBandFamilyMod Γ b) (hb' : IsBandFamilyMod Γ b')
    (hper : ∀ i s t, b' i (s + 1, t) - b' i (s, t) = b i (s + 1, t) - b i (s, t))
    (hcore : ∀ i s, b' i (s, 0) = b i (s, 0))
    (hind : ∀ i s, LinearIndependent ℝ ![fderiv ℝ (b i) (s, 0) (1, 0),
      fderiv ℝ (b i) (s, 0) (0, 1), fderiv ℝ (b' i) (s, 0) (0, 1)])
    {L L' : FramedLink I M} (hL : (L : Set M) = π '' bandSet b)
    (hL' : (L' : Set M) = π '' bandSet b') : L.IsotopicB L' := by
  refine hπ.isotopic_of_core_eq hb hb' hper hcore (fun i s u _ x y h => ?_) hL hL'
  have key := Fintype.linearIndependent_iff.1 (hind i s) ![x, y * (1 - u), y * u] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [← h]
    module)
  have h1 : y * (1 - u) = 0 := key 1
  have h2 : y * u = 0 := key 2
  linarith

/-- Turning bands about their cores, upstairs, when the bands leave the cores to the same side:
if along each core the transverse derivative of `b'` is a positive multiple of that of `b` plus
a multiple of the velocity of the core, the two families of bands modulo `Γ`, with the same core
curves and period vectors, sweep out isotopic framed links downstairs. -/
theorem IsLatticeCover.isotopic_of_core_eq_of_pos {π : V → M}
    {Γ : AddSubgroup V} (hπ : IsLatticeCover I π Γ) {n : ℕ} {b b' : Fin n → ℝ × ℝ → V}
    (hb : IsBandFamilyMod Γ b) (hb' : IsBandFamilyMod Γ b')
    (hper : ∀ i s t, b' i (s + 1, t) - b' i (s, t) = b i (s + 1, t) - b i (s, t))
    (hcore : ∀ i s, b' i (s, 0) = b i (s, 0))
    (hpos : ∀ i s, ∃ c : ℝ, 0 < c ∧ ∃ d : ℝ, fderiv ℝ (b' i) (s, 0) (0, 1) =
      c • fderiv ℝ (b i) (s, 0) (0, 1) + d • fderiv ℝ (b i) (s, 0) (1, 0))
    {L L' : FramedLink I M} (hL : (L : Set M) = π '' bandSet b)
    (hL' : (L' : Set M) = π '' bandSet b') : L.IsotopicB L' := by
  refine hπ.isotopic_of_core_eq hb hb' hper hcore (fun i s u hu x y h => ?_) hL hL'
  obtain ⟨c, hc, d, hcd⟩ := hpos i s
  have hinj := hb.2.2.1 i s 0 (by simp)
  have key : fderiv ℝ (b i) (s, 0) ((x + y * (u * d), y * (1 - u + u * c)) : ℝ × ℝ) = 0 := by
    have e2 : ((x + y * (u * d), y * (1 - u + u * c)) : ℝ × ℝ) =
        (x + y * (u * d)) • ((1 : ℝ), (0 : ℝ)) + (y * (1 - u + u * c)) • ((0 : ℝ), (1 : ℝ)) := by
      simp
    rw [e2, map_add, map_smul, map_smul]
    rw [hcd] at h
    rw [← h]
    module
  have hz := hinj (a₂ := 0) (by rw [key, map_zero])
  rw [Prod.mk_eq_zero] at hz
  have hpos' : 0 < 1 - u + u * c := by
    rcases hu.1.eq_or_lt with h | h
    · rw [← h]
      norm_num
    · have := mul_pos h hc
      linarith [hu.2]
  exact (mul_eq_zero.1 hz.2).resolve_right hpos'.ne'

end Skein
