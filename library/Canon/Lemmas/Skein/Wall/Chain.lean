/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.EndOrder
import Canon.Lemmas.Skein.Wall.FamilyTrans
import Canon.Lemmas.Skein.Wall.GermOfTangle
import Canon.Lemmas.Skein.Wall.WallEquiv

/-!
# The wall chain theorem for stated tangles, from its inputs

Two stated tangles of a surface which are transverse to the wall over a wall curve `W` and
isotopic are equivalent under the moves of the wall presentation (`Skein.KRel.WallEquiv`).  This
file assembles the statement from the chain theorem for germs and the comparison of the
parametrisations of one tangle, which are taken as hypotheses.

An isotopy is a family of parametrisations, and its two ends need not be the parametrisations
which cross the wall vertically.  At each end the germ of the end of the isotopy is joined to
the vertical parametrisation, up to a change of the parameters, by a family of germs.  The
three families, the first run through backwards, form one family of germs; the chain theorem
for germs is applied to it, with the states of the isotopy, and its two ends are compared with
the two tangles.  The states of the isotopy are the states of the two tangles at the ends of
the germs, because a family of germs does not permute the ends
(`Skein.KRel.IsTangleGermFamily.exists_end_eq_of_isReparam`).

## Main results

* `Skein.KRel.isTangleGermFamily_clampArc`: the germs of an isotopy of stated tangles.
* `Skein.KRel.exists_isTangleGermFamily_join`: three families of germs which agree at their
  junctions are run through by one family, the first one backwards.
* `Skein.KRel.wallEquiv_of_isotopicB_of`: the wall chain theorem for stated tangles, from the
  chain theorem for germs (`hchain`), the existence of vertical realisations (`hreal`), the
  comparison of two parametrisations of one tangle (`hparam`) and the comparison of a transverse
  tangle with the vertical realisations of the germs of its vertical parametrisation (`hrep`).
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-! ### Families of germs -/

section Families

variable {X : Set S} {n m : ℕ}

/-- **The germs of an isotopy.**  A smooth family of parametrisations of boundary tangles, with
the transversal variable of the bands with ends clamped, is a family of germs of tangles. -/
theorem isTangleGermFamily_clampArc {c : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {a : ℝ → Fin m → ℝ × ℝ → S × ℝ} (hdef : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c a)
    (hpar : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I X (c u) (a u)) :
    IsTangleGermFamily I X c fun u => clampArc (a u) := by
  have hφ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, bandClamp q.2.2) :=
    contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_bandClamp.comp (contDiff_snd.comp contDiff_snd)))
  refine ⟨hdef.1, fun j => ?_, fun u hu => (hpar u hu).isTangleGerm_clampArc⟩
  refine (hdef.2 j).comp hφ.contMDiff.contMDiffOn ?_
  rintro ⟨u, t, s⟩ ⟨-, hp⟩
  exact ⟨mem_univ _, prodMap_bandClamp_mem_bandRect hp⟩

/-- **Joining three families.**  Three families of germs of tangles such that the second begins
where the first begins and the third begins where the second ends are run through by one family
of germs of tangles, from the end of the first family to the end of the third: the first family
backwards, then the second, then the third. -/
theorem exists_isTangleGermFamily_join {C₁ C₂ C₃ : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {A₁ A₂ A₃ : ℝ → Fin m → ℝ × ℝ → S × ℝ} (h₁ : IsTangleGermFamily I X C₁ A₁)
    (h₂ : IsTangleGermFamily I X C₂ A₂) (h₃ : IsTangleGermFamily I X C₃ A₃)
    (hC₁₂ : C₁ 0 = C₂ 0) (hA₁₂ : A₁ 0 = A₂ 0) (hC₂₃ : C₂ 1 = C₃ 0) (hA₂₃ : A₂ 1 = A₃ 0) :
    ∃ (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ),
      IsTangleGermFamily I X C A ∧ C 0 = C₁ 1 ∧ A 0 = A₁ 1 ∧ C 1 = C₃ 1 ∧ A 1 = A₃ 1 := by
  have hmaps : MapsTo (fun u : ℝ => 1 - u) (Icc 0 1) (Icc 0 1) := fun u hu =>
    ⟨sub_nonneg.2 hu.2, sub_le_self 1 hu.1⟩
  have hrev := h₁.comp (τ := fun u : ℝ => 1 - u) (by fun_prop) hmaps
  obtain ⟨K₁, L₁, hK₁, hK₁0, hL₁0, hK₁1, hL₁1, -⟩ :=
    hrev.trans h₂ (by simp [hC₁₂]) (by simp [hA₁₂])
  obtain ⟨K₂, L₂, hK₂, hK₂0, hL₂0, hK₂1, hL₂1, -⟩ :=
    hK₁.trans h₃ (hK₁1.trans hC₂₃) (hL₁1.trans hA₂₃)
  refine ⟨K₂, L₂, hK₂, ?_, ?_, hK₂1, hL₂1⟩
  · rw [hK₂0, hK₁0]
    simp
  · rw [hL₂0, hL₁0]
    simp

end Families

/-! ### The wall chain theorem for stated tangles -/

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-- **The wall chain theorem for stated tangles, from its inputs.**  Two stated tangles
transverse to the wall over `W` which are isotopic are equivalent under the moves of the wall
presentation, provided that:

* `hchain`: any vertical realisations, with the same states, of the two ends of a family of
  germs of tangles whose two ends have cores in good position are equivalent (the chain theorem
  for germs);
* `hreal`: a germ of a tangle with cores in good position has a vertical realisation, for every
  choice of states;
* `hparam`: two parametrisations of one tangle are joined by a family of germs of tangles, up to
  a change of the parameters: the family starts at the germ of the first one and ends at the
  second one with other parameters;
* `hrep`: for a parametrisation of a stated tangle transverse to the wall which crosses `W × ℝ`
  vertically and transversally, the cores of a germ which is this parametrisation with other
  parameters are in good position, and the tangle is equivalent to every vertical realisation
  of the germ whose states are those of the tangle at the ends of the germ. -/
theorem wallEquiv_of_isotopicB_of [T2Space S] (o : Manifold.Orientation I S) {W : Set S}
    (hchain : ∀ {n m : ℕ} {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
      {σ : Fin m → Bool → ℤˣ} {T T' : StatedSurfaceTangle I S},
      IsTangleGermFamily I (I.boundary S) C A → IsCoreGood o W (C 0) (A 0) →
      IsCoreGood o W (C 1) (A 1) → IsVerticalRealisation I W (C 0) (A 0) σ T →
      IsVerticalRealisation I W (C 1) (A 1) σ T' → WallEquiv o W T T')
    (hreal : ∀ {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGerm I (I.boundary S) c a → IsCoreGood o W c a → ∀ σ : Fin m → Bool → ℤˣ,
      ∃ T, IsVerticalRealisation I W c a σ T)
    (hparam : ∀ {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
      {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ},
      IsTangleParam I (I.boundary S) c a → IsTangleParam I (I.boundary S) c' a' →
      bandSystemSet c a = bandSystemSet c' a' →
      ∃ (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ),
        IsTangleGermFamily I (I.boundary S) C A ∧ C 0 = c ∧ A 0 = clampArc a ∧
        IsReparam I (C 1) (A 1) c' a')
    (hrep : ∀ {T : StatedSurfaceTangle I S} {n m n' m' : ℕ}
      {cl : Fin n' → ℝ × ℝ → S × ℝ} {al : Fin m' → ℝ × ℝ → S × ℝ} {σ' : Fin m' → Bool → ℤˣ}
      {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ},
      T.IsWallTransverse W → IsTangleParam I (I.boundary S) cl al →
      T.1 = (bandSystemSet cl al, bandEnds al σ') →
      (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cl i p).1 ∈ W →
        IsVerticalCrossing I W (cl i) p) →
      (∀ j, ∀ p ∈ bandRect, (al j p).1 ∈ W → IsVerticalCrossing I W (al j) p) →
      IsTangleGerm I (I.boundary S) c a → IsReparam I c a cl al →
      IsCoreGood o W c a ∧ ∀ σ : Fin m → Bool → ℤˣ,
        (∀ j, a j (0, 0) ∈ T.1.2 (σ j false) ∧ a j (1, 0) ∈ T.1.2 (σ j true)) →
        ∀ T', IsVerticalRealisation I W c a σ T' → WallEquiv o W T T')
    {T T' : StatedSurfaceTangle I S} (hT : T.IsWallTransverse W)
    (hT' : T'.IsWallTransverse W) (h : T.IsotopicB T') : WallEquiv o W T T' := by
  obtain ⟨n₁, m₁, cl, al, σ₁, hp, hTp, hcl, hal, -⟩ := id hT
  obtain ⟨n₂, m₂, cl', al', σ₂, hp', hTp', hcl', hal', -⟩ := id hT'
  obtain ⟨n, m, c, a, σ, hdef, hpar, h0, h1⟩ := h
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hset : bandSystemSet (c 0) (a 0) = bandSystemSet cl al :=
    congrArg Prod.fst (h0.symm.trans hTp)
  have hset' : bandSystemSet (c 1) (a 1) = bandSystemSet cl' al' :=
    congrArg Prod.fst (h1.symm.trans hTp')
  -- the three families of germs: they agree at the two junctions
  obtain ⟨C₁, A₁, hG₁, hC₁, hA₁, hre₁⟩ := hparam (hpar 0 hz) hp hset
  obtain ⟨C₃, A₃, hG₃, hC₃, hA₃, hre₃⟩ := hparam (hpar 1 ho) hp' hset'
  have hG₂ : IsTangleGermFamily I (I.boundary S) c fun u => clampArc (a u) :=
    isTangleGermFamily_clampArc hdef hpar
  obtain ⟨C, A, hG, hC0, hA0, hC1, hA1⟩ :=
    exists_isTangleGermFamily_join hG₁ hG₂ hG₃ hC₁ hA₁ hC₃.symm hA₃.symm
  -- the two ends of the whole family and the two tangles
  obtain ⟨hgood₁, hrep₁⟩ := hrep hT hp hTp hcl hal (hG₁.isTangleGerm ho) hre₁
  obtain ⟨hgood₃, hrep₃⟩ := hrep hT' hp' hTp' hcl' hal' (hG₃.isTangleGerm ho) hre₃
  have hσ₁ : ∀ j, A₁ 1 j (0, 0) ∈ T.1.2 (σ j false) ∧ A₁ 1 j (1, 0) ∈ T.1.2 (σ j true) := by
    intro j
    obtain ⟨⟨s, hs, e⟩, ⟨s', hs', e'⟩⟩ := hG₁.exists_end_eq_of_isReparam (hpar 0 hz) hp hset
      (fun j t _ => by rw [hA₁, clampArc_zero]) hre₁ j
    rw [h0]
    exact ⟨⟨j, s, hs, Or.inl ⟨rfl, e⟩⟩, ⟨j, s', hs', Or.inr ⟨rfl, e'⟩⟩⟩
  have hσ₃ : ∀ j, A₃ 1 j (0, 0) ∈ T'.1.2 (σ j false) ∧ A₃ 1 j (1, 0) ∈ T'.1.2 (σ j true) := by
    intro j
    obtain ⟨⟨s, hs, e⟩, ⟨s', hs', e'⟩⟩ := hG₃.exists_end_eq_of_isReparam (hpar 1 ho) hp' hset'
      (fun j t _ => by rw [hA₃, clampArc_zero]) hre₃ j
    rw [h1]
    exact ⟨⟨j, s, hs, Or.inl ⟨rfl, e⟩⟩, ⟨j, s', hs', Or.inr ⟨rfl, e'⟩⟩⟩
  obtain ⟨T₁, hT₁⟩ := hreal (hG₁.isTangleGerm ho) hgood₁ σ
  obtain ⟨T₃, hT₃⟩ := hreal (hG₃.isTangleGerm ho) hgood₃ σ
  have hmid : WallEquiv o W T₁ T₃ :=
    hchain hG (by rw [hC0, hA0]; exact hgood₁) (by rw [hC1, hA1]; exact hgood₃)
      (by rw [hC0, hA0]; exact hT₁) (by rw [hC1, hA1]; exact hT₃)
  exact ((hrep₁ σ hσ₁ T₁ hT₁).trans hmid).trans (hrep₃ σ hσ₃ T₃ hT₃).symm

end Skein.KRel
