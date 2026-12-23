/-
The small case assembled from the sweep, the curves of the middle level and the descent.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.CableLevel
import Canon.Lemmas.Manifold3.Compressible
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.Levels
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.CableRegular
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.SweepOut

/-!
# The small case on Seifert blocks

On blocks with a sweep-out, the image of an exceptional fibre under a diffeomorphism is isotopic
to an exceptional fibre of the same multiplicity, given five facts: a fibre of good
multiplicity goes into a regular level; on a middle level its complement is compressible; then a
regular fibre goes into a middle level as a proper power on both sides, off a disc of each; such
a curve misses a pair of discs of the two sides whose boundaries cross twice; and an essential
curve that is a proper power on both sides and misses such a pair goes onto a round torus about a
core, the bottom having a unit residue if any solid torus has one. A regular fibre carried there
is isotopic to a regular fibre.

## Main definitions

* `Manifold3.SeifertIsotopy.IsGoodIndex`: a largest multiplicity, `3` for `(2, 3, 5)`.
* `Manifold3.SeifertIsotopy.HasUnitResidue`: the fibre slope of a solid torus has residue `±1`.
* `Manifold3.SeifertIsotopy.IsSideDisc`: an essential disc of a level on one side.
* `Manifold3.SeifertIsotopy.IsProperPowerCurve`: a simple closed curve that is a proper power in
  a set.
* `Manifold3.SeifertIsotopy.IsPair`: discs of the two sides whose boundaries cross twice, one
  separating the level and one not.
* `Manifold3.SeifertIsotopy.IsPassable`: an isotopy carries a curve of a level out of its part.

## Main results

* `Manifold3.SeifertIsotopy.exists_isGoodIndex`
* `Manifold3.SeifertIsotopy.exists_isotopic_core_of_sweep`
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- A largest multiplicity, except that it is the one equal to `3` for `(2, 3, 5)`. -/
def IsGoodIndex (β : Fin 3 → ℤ) (i : Fin 3) : Prop :=
  if β 0 = 2 ∧ (β 1 = 3 ∧ β 2 = 5 ∨ β 1 = 5 ∧ β 2 = 3) then β i = 3 else ∀ j, β j ≤ β i

/-- The fibre slope of the `i`th solid torus has residue `1` or `-1` modulo its multiplicity. -/
def HasUnitResidue (β b : Fin 3 → ℤ) (i : Fin 3) : Prop :=
  β i ∣ b i - 1 ∨ β i ∣ b i + 1

/-- Some multiplicity is good. -/
theorem exists_isGoodIndex (β : Fin 3 → ℤ) : ∃ i, IsGoodIndex β i := by
  simp only [IsGoodIndex]
  split_ifs with h
  · rcases h.2 with h' | h'
    exacts [⟨1, h'.1⟩, ⟨2, h'.2⟩]
  · exact Finite.exists_max β

/-- A good multiplicity is at least three. -/
theorem IsGoodIndex.three_le {β : Fin 3 → ℤ} {i : Fin 3} (h : IsGoodIndex β i)
    (h1 : 3 ≤ β 1) : 3 ≤ β i := by
  unfold IsGoodIndex at h
  split_ifs at h with h'
  exacts [h.ge, h1.trans (h 1)]

variable {M : Type*} [TopologicalSpace M]

/-- An essential disc of the level `L` inside the side `A`. -/
def IsSideDisc (L A D : Set M) : Prop :=
  IsEssentialDiscRel L D ∧ D ⊆ A

/-- The simple closed curve `γ` is homotopic in `A` to a loop run at least twice. -/
def IsProperPowerCurve (A γ : Set M) : Prop :=
  ∃ (g u : C(Circle, A)) (n : ℕ), 2 ≤ n ∧ Injective g ∧ range (Subtype.val ∘ g) = γ ∧
    g.Homotopic (u.comp ⟨fun z => z ^ n, by fun_prop⟩)

/-- The circle of `m` does not separate `L`, that of `D` does, and the circle of `m` runs through
each part without separating it. -/
def IsVerticalPair (L m D : Set M) : Prop :=
  IsPreconnected (L \ m) ∧ ¬IsPreconnected (L \ D) ∧ ∀ x ∈ L \ D,
    (connectedComponentIn (L \ D) x ∩ m).Nonempty ∧
      IsPreconnected (connectedComponentIn (L \ D) x \ m)

/-- Essential discs `E` of `A` and `E'` of `A'` whose circles on `L` meet twice, one of them
separating and crossed once in each part by the other, which does not separate. -/
def IsPair (L A A' E E' : Set M) : Prop :=
  IsSideDisc L A E ∧ IsSideDisc L A' E' ∧ (E ∩ E' ∩ L).ncard = 2 ∧
    (IsVerticalPair L E E' ∨ IsVerticalPair L E' E)

/-- If `S` separates `L`, an isotopy of the ambient space carries `γ` into `L` off the part of
`L \ S` that holds it. -/
def IsPassable (L S γ : Set M) : Prop :=
  ¬IsPreconnected (L \ S) → ∀ x ∈ γ, ∃ k : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ k 1 ∧
    k '' γ ⊆ L ∧ Disjoint (k '' γ) (connectedComponentIn (L \ S) x)

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  {B : SeifertBlocks o α β a b} {hβ : ∀ i, 0 < β i} {I : SeifertSymbol} {ε : ℝ}

/-- The core of the `i`th solid torus. -/
abbrev coreSet (B : SeifertBlocks o α β a b) (i : Fin 3) : Set M :=
  range fun t => B.torus i (t, 0)

/-- **The small case, assembled.** -/
theorem exists_isotopic_core_of_sweep (hI : I.IsNormalised)
    (hB : (B.fibration hβ).HasInvariants o I) (hsmall : I.IsSmallBase) (hβ2 : ∀ i, 2 ≤ β i)
    (hs : B.IsSweep ε)
    (hres : ∀ j, HasUnitResidue β b j → HasUnitResidue β b 0) (f : M ≃ₜ M)
    (hlevel : ∀ i, IsGoodIndex β i → ∃ k : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ k 1 ∧
      ∃ t ∈ Ioo (-6 : ℝ) 6, t ≠ SeifertBlocks.Sweep.lowSaddle ε ∧
        t ≠ SeifertBlocks.Sweep.highSaddle ε ∧ k '' (f '' coreSet B i) ⊆ B.height ε ⁻¹' {t})
    (hcompress : ∀ i, IsGoodIndex β i → ∀ k : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ k 1 →
      ∀ t ∈ Ioo (SeifertBlocks.Sweep.lowSaddle ε) (SeifertBlocks.Sweep.highSaddle ε),
        k '' (f '' coreSet B i) ⊆ B.height ε ⁻¹' {t} →
          ∃ A ∈ ({B.height ε ⁻¹' Iic t, B.height ε ⁻¹' Ici t} : Set (Set M)), ∃ D,
            IsSideDisc (B.height ε ⁻¹' {t}) A D ∧ Disjoint D (k '' (f '' coreSet B i)))
    (hcurve : ∀ i, IsGoodIndex β i → ∀ k : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ k 1 →
      ∀ t ∈ Ioo (SeifertBlocks.Sweep.lowSaddle ε) (SeifertBlocks.Sweep.highSaddle ε),
        k '' (f '' coreSet B i) ⊆ B.height ε ⁻¹' {t} →
          ∀ A ∈ ({B.height ε ⁻¹' Iic t, B.height ε ⁻¹' Ici t} : Set (Set M)), ∀ D,
            IsSideDisc (B.height ε ⁻¹' {t}) A D → Disjoint D (k '' (f '' coreSet B i)) →
              ∃ W : (B.fibration hβ).FibredTube, W.α = 1 ∧
                ∃ k' : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ k' 1 ∧
                  ∃ t' ∈ Ioo (SeifertBlocks.Sweep.lowSaddle ε) (SeifertBlocks.Sweep.highSaddle ε),
                    k' '' (f '' W.core) ⊆ B.height ε ⁻¹' {t'} ∧
                    IsProperPowerCurve (B.height ε ⁻¹' Iic t') (k' '' (f '' W.core)) ∧
                    IsProperPowerCurve (B.height ε ⁻¹' Ici t') (k' '' (f '' W.core)) ∧
                    ∃ E E', IsSideDisc (B.height ε ⁻¹' {t'}) (B.height ε ⁻¹' Iic t') E ∧
                      IsSideDisc (B.height ε ⁻¹' {t'}) (B.height ε ⁻¹' Ici t') E' ∧
                      Disjoint (E ∪ E') (k' '' (f '' W.core)))
    (hpair : ∀ W : (B.fibration hβ).FibredTube, W.α = 1 →
      ∀ k : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ k 1 →
        ∀ t ∈ Ioo (SeifertBlocks.Sweep.lowSaddle ε) (SeifertBlocks.Sweep.highSaddle ε),
          k '' (f '' W.core) ⊆ B.height ε ⁻¹' {t} →
          IsProperPowerCurve (B.height ε ⁻¹' Iic t) (k '' (f '' W.core)) →
          IsProperPowerCurve (B.height ε ⁻¹' Ici t) (k '' (f '' W.core)) →
          ∀ E E', IsSideDisc (B.height ε ⁻¹' {t}) (B.height ε ⁻¹' Iic t) E →
            IsSideDisc (B.height ε ⁻¹' {t}) (B.height ε ⁻¹' Ici t) E' →
            Disjoint (E ∪ E') (k '' (f '' W.core)) →
              ∃ D D', IsPair (B.height ε ⁻¹' {t}) (B.height ε ⁻¹' Iic t) (B.height ε ⁻¹' Ici t)
                D D' ∧ Disjoint (D ∪ D') (k '' (f '' W.core)) ∧
                IsPassable (B.height ε ⁻¹' {t}) D (k '' (f '' W.core)) ∧
                IsPassable (B.height ε ⁻¹' {t}) D' (k '' (f '' W.core)))
    (hdescent : (∀ j, HasUnitResidue β b j → HasUnitResidue β b 0) →
      ∀ t ∈ Ioo (SeifertBlocks.Sweep.lowSaddle ε) (SeifertBlocks.Sweep.highSaddle ε), ∀ D D',
        IsPair (B.height ε ⁻¹' {t}) (B.height ε ⁻¹' Iic t) (B.height ε ⁻¹' Ici t) D D' →
        ∀ γ ⊆ B.height ε ⁻¹' {t}, Disjoint (D ∪ D') γ →
          IsPassable (B.height ε ⁻¹' {t}) D γ → IsPassable (B.height ε ⁻¹' {t}) D' γ →
          IsProperPowerCurve (B.height ε ⁻¹' Iic t) γ →
          IsProperPowerCurve (B.height ε ⁻¹' Ici t) γ →
          (∃ g : C(Circle, M), Injective g ∧ range g = γ ∧ ¬g.Nullhomotopic) →
          ∃ h : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ h 1 ∧ ∃ j r, 0 < r ∧
            h '' γ ⊆ B.openTorus j '' {c | ‖c.1‖ = r}) :
    ∃ V W : (B.fibration hβ).FibredTube, V.α = W.α ∧ ∃ k : M ≃ₜ M,
      Homeomorph.IsotopicThrough ⊤ k 1 ∧ k '' (f '' V.core) = W.core := by
  obtain ⟨i, hi⟩ := exists_isGoodIndex β
  obtain ⟨k, hk, t, ht, htl, hth, hkt⟩ := hlevel i hi
  have hα : ∀ j, 2 ≤ (B.coreTube hβ j).α := fun j => by
    have := B.coreTube_α hβ j
    have := hβ2 j
    omega
  by_cases htm : t ∈ Ioo (SeifertBlocks.Sweep.lowSaddle ε) (SeifertBlocks.Sweep.highSaddle ε)
  · obtain ⟨A, hA, D, hD, hdisj⟩ := hcompress i hi k hk t htm hkt
    obtain ⟨W, hW, k', hk', t', ht', hsub, hp, hp', E, E', hE, hE', hEd⟩ :=
      hcurve i hi k hk t htm hkt A hA D hD hdisj
    obtain ⟨E₁, E₂, hEp, hEd', hE₁, hE₂⟩ := hpair W hW k' hk' t' ht' hsub hp hp' E E' hE hE' hEd
    have hess : ∃ g : C(Circle, M), Injective g ∧ range g = k' '' (f '' W.core) ∧
        ¬g.Nullhomotopic := by
      refine ⟨((f.trans k' : C(M, M))).comp (SeifertFibration.coreLoop W),
        (f.trans k').injective.comp (SeifertFibration.injective_coreLoop W), ?_, fun hn => ?_⟩
      · rw [ContinuousMap.coe_comp, range_comp, SeifertFibration.range_coreLoop]
        simp [image_image]
      · refine SeifertFibration.not_nullhomotopic_coreLoop_regular hI hB hsmall W hW ?_
        have := hn.comp_right ((f.trans k').symm : C(M, M))
        rwa [← ContinuousMap.comp_assoc, show ((f.trans k').symm : C(M, M)).comp
          (f.trans k' : C(M, M)) = ContinuousMap.id M from ContinuousMap.ext fun x =>
            (f.trans k').symm_apply_apply x, ContinuousMap.id_comp] at this
    obtain ⟨h, hh, j, r, hr, hsub'⟩ :=
      hdescent hres t' ht' E₁ E₂ hEp _ hsub hEd' hE₁ hE₂ hp hp' hess
    have hq : ((β j).natAbs : ℤ) = β j := Int.natAbs_of_nonneg (hβ j).le
    have hn : 2 ≤ (β j).natAbs := by have := hβ2 j; omega
    obtain ⟨V, hV, d, hd, himg⟩ := SeifertFibration.exists_isotopic_image_regular_of_subset_torus
      hI hB hsmall (f.trans (k'.trans h)) W hW
      ((B.isTubeOver_orbits_openTorus hq (Int.natAbs_ne_zero.2 (hβ j).ne')).isTube
        (S := B.fibration hβ) rfl) hn hr (by
        rintro _ ⟨x, hx, rfl⟩
        exact hsub' ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩)
    refine ⟨W, V, hW.trans hV.symm, d * (h * k'), by simpa using hd.mul (hh.mul hk'), ?_⟩
    rw [← himg]
    simp [image_image]
  · have hout : t < SeifertBlocks.Sweep.lowSaddle ε ∨ SeifertBlocks.Sweep.highSaddle ε < t := by
      by_contra hc
      push Not at hc
      exact htm ⟨lt_of_le_of_ne hc.1 (Ne.symm htl), lt_of_le_of_ne hc.2 hth⟩
    have key : ∃ (Φ : M ≃ₜ M) (j : Fin 3) (r : ℝ), Homeomorph.IsotopicThrough ⊤ Φ 1 ∧ 0 < r ∧
        Φ '' (k '' (f '' coreSet B i)) ⊆ B.openTorus j '' {c | ‖c.1‖ = r} := by
      have hmem : ∀ (j : Fin 3) (r s : ℝ) (w : ℂ), ‖w‖ = r →
          B.torus j (s, w) ∈ B.openTorus j '' {c | ‖c.1‖ = r} := fun j r s w hw =>
        ⟨(w, Circle.exp s), hw, B.openTorus_exp j w s⟩
      rcases hout with h | h
      · obtain ⟨r, hr, -, Φ, hΦ, hΦe⟩ := hs.exists_sublevel_eq ⟨ht.1, h⟩
        refine ⟨Φ.toHomeomorph⁻¹, 0, r, by simpa using hΦ.inv, hr, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨s, w, hw, hx⟩ := (hΦe (Φ.symm y)).2.1 (by simpa using hkt hy)
        show Φ.symm y ∈ _
        exact hx ▸ hmem 0 r s w hw
      · obtain ⟨r, hr, hr31, Φ, hΦ, hΦe⟩ := hs.exists_superlevel_eq ⟨h, ht.2⟩
        set K := Φ.toHomeomorph.symm '' (k '' (f '' coreSet B i))
        have hKc : IsPreconnected K := by
          refine ((((isPreconnected_range ?_).image _ f.continuous.continuousOn).image _
            k.continuous.continuousOn).image _ Φ.toHomeomorph.symm.continuous.continuousOn)
          exact (B.contMDiff_torus i).continuous.comp (by fun_prop)
        set T : Fin 3 → Set M := fun j => B.openTorus j '' {c | ‖c.1‖ = r}
        have hK : K ⊆ T 1 ∪ T 2 := by
          rintro _ ⟨y, hy, rfl⟩
          obtain ⟨j, hj, s, w, hw, hx⟩ := (hΦe (Φ.symm y)).2.1 (by simpa using hkt hy)
          have hx' : Φ.symm y ∈ T j := hx ▸ hmem j r s w hw
          rcases hj with rfl | rfl
          exacts [Or.inl hx', Or.inr hx']
        have hT : ∀ j, IsCompact (T j) := fun j => by
          have : {c : ℂ × Circle | ‖c.1‖ = r} = Metric.sphere (0 : ℂ) r ×ˢ univ := by
            ext; simp
          show IsCompact (B.openTorus j '' _)
          rw [this]
          exact ((isCompact_sphere _ _).prod isCompact_univ).image
            (B.isOpenEmbedding_openTorus j).continuous
        have hdis : Disjoint (T 1) (T 2) := by
          rw [Set.disjoint_left]
          rintro _ ⟨⟨w, u⟩, hw, rfl⟩ ⟨⟨w', u'⟩, hw', he⟩
          obtain ⟨s, rfl⟩ := Circle.exp_surjective u
          obtain ⟨s', rfl⟩ := Circle.exp_surjective u'
          rw [B.openTorus_exp, B.openTorus_exp] at he
          exact absurd ((B.torus_eq_iff _ _ _ _ _ _).1 he).1 (by decide)
        rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hKc) _ _ (hT 1).isClosed
          (hT 2).isClosed hK (by rw [hdis.inter_eq, inter_empty]) with hK' | hK'
        exacts [⟨Φ.toHomeomorph⁻¹, 1, r, by simpa using hΦ.inv, hr, hK'⟩,
          ⟨Φ.toHomeomorph⁻¹, 2, r, by simpa using hΦ.inv, hr, hK'⟩]
    obtain ⟨Φ, j, r, hΦ, hr, hsub⟩ := key
    have hq : ((β j).natAbs : ℤ) = β j := Int.natAbs_of_nonneg (hβ j).le
    have hn : 2 ≤ (β j).natAbs := by have := hβ2 j; omega
    have hV : (f.trans (k.trans Φ)) '' (B.coreTube hβ i).core ⊆
        B.openTorus j '' {c | ‖c.1‖ = r} := by
      rw [B.core_coreTube hβ]
      rintro _ ⟨x, hx, rfl⟩
      exact hsub ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨W, hVW, d, hd, himg⟩ := SeifertFibration.exists_isotopic_image_core_of_subset_torus
      hI hB hsmall (f.trans (k.trans Φ)) (B.coreTube hβ i) (hα i)
      ((B.isTubeOver_orbits_openTorus hq (Int.natAbs_ne_zero.2 (hβ j).ne')).isTube
        (S := B.fibration hβ) rfl) hn hr hV
    refine ⟨B.coreTube hβ i, W, hVW, d * (Φ * k), ?_, ?_⟩
    · simpa using hd.mul (hΦ.mul hk)
    · rw [← himg]
      simp [image_image]

end Manifold3.SeifertIsotopy

end
