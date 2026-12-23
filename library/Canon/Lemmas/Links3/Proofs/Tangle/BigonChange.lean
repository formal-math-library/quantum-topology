/-
A strand of a parametrised tangle pushed over another one, and the second Reidemeister move.
-/
import Canon.Lemmas.Links3.Proofs.Tangle.StrandWindows

/-!
# Pairs of crossings in windows and the tangency move

`TangleB.IsBigonChange` compares two parametrised tangles that are the same curves outside two
windows of parameters, of which the first crosses over the second twice in one of the tangles.
`TangleB.IsTangencyMove` compares the images of two tangles that agree outside a rectangle of the
plane.

## Main results

* `Published3.Links.BigonChange.isTangencyMove_iff_exists_isBigonChange`: two tangles are related by
  a tangency move exactly when their images have parametrisations that differ by a pair of crossings
  in two windows that fill a rectangle.
-/

open Set TangleB

namespace Published3.Links.BigonChange

open CurlChange (SameImage)
open StrandWindows

variable {k l : ℕ} {S S' T T' : TangleB k l}

/-- **A pair of crossings in windows that fill a rectangle** is one in the sense of the second
Reidemeister move. -/
theorem addsBigon_of_isBigonChange {a b : ℝ × ℝ} {x : Fin 2 → Fin k ⊕ Fin l}
    {lo hi σ τ : Fin 2 → ℝ} (h : IsBigonChange S S' x lo hi σ τ) (hS : Fills S a b x lo hi)
    (hS' : Fills S' a b x lo hi) : AddsBigon S S' := by
  have hlt := h.base.lt
  have hend (R : TangleB k l) (j : Fin 2) : strand R x lo hi j 0 = R.curve (x j) (lo j) ∧
      strand R x lo hi j 1 = R.curve (x j) (hi j) := by simp [strand]
  have h0 (j : Fin 2) : strand S x lo hi j 0 = strand S' x lo hi j 0 := by
    rw [(hend S j).1, (hend S' j).1, curve_end_eq h.base j (Or.inl rfl)]
  have h1 (j : Fin 2) : strand S x lo hi j 1 = strand S' x lo hi j 1 := by
    rw [(hend S j).2, (hend S' j).2, curve_end_eq h.base j (Or.inr rfl)]
  have hcov {R : TangleB k l} (hR : Fills R a b x lo hi) : R.carrier ∩ proj ⁻¹' rect a b =
      strand R x lo hi 0 '' Icc 0 1 ∪ strand R x lo hi 1 '' Icc 0 1 := by
    rw [hR.carrier_inter, image_strand hlt, image_strand hlt]
    ext p
    simp [Fin.exists_fin_two]
  have hdisj {R R' : TangleB k l} (hR : IsLocalChange R R' x lo hi) :
      Disjoint (strand R x lo hi 0 '' Icc 0 1) (strand R x lo hi 1 '' Icc 0 1) := by
    rw [image_strand hlt, image_strand hlt, Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
    exact (apart_of_isLocalChange hR).ne 0 1 (by decide) s hs t ht e.symm
  have hσ (i : Fin 2) : σ i ∈ Icc (lo 0) (hi 0) := Ioo_subset_Icc_self (h.mem₀ i)
  have hτ (i : Fin 2) : τ i ∈ Icc (lo 1) (hi 1) := Ioo_subset_Icc_self (h.mem₁ i)
  have hmem {R : TangleB k l} (hR : Fills R a b x lo hi) (j : Fin 2) {t : ℝ}
      (ht : t ∈ Icc (lo j) (hi j)) : R.curve (x j) t ∈ R.carrier ∩ proj ⁻¹' rect a b :=
    hR.carrier_inter.superset (mem_iUnion.2 ⟨j, t, ht, rfl⟩)
  have hpar {R : TangleB k l} (hR : Fills R a b x lo hi) {p : ℝ × ℝ × ℝ} (hp : p ∈ R.carrier)
      (hpr : proj p ∈ rect a b) : ∃ j, ∃ t ∈ Icc (lo j) (hi j), R.curve (x j) t = p :=
    mem_iUnion.1 (hR.carrier_inter.subset ⟨hp, hpr⟩)
  have hcross : S'.crossings ∩ rect a b =
      {proj (S'.curve (x 0) (σ 0)), proj (S'.curve (x 0) (σ 1))} := by
    have hi' (i : Fin 2) : proj (S'.curve (x 0) (σ i)) ∈ S'.crossings ∩ rect a b :=
      ⟨⟨_, (hmem hS' 0 (hσ i)).1, _, (hmem hS' 1 (hτ i)).1,
        (apart_of_isLocalChange h.base.symm).ne 0 1 (by decide) _ (hσ i) _ (hτ i), rfl,
        (h.proj_eq i).symm⟩,
        (hmem hS' 0 (hσ i)).2⟩
    refine Subset.antisymm ?_ (insert_subset (hi' 0) (singleton_subset_iff.2 (hi' 1)))
    have key (s t : ℝ) (hs : s ∈ Icc (lo 0) (hi 0)) (ht : t ∈ Icc (lo 1) (hi 1))
        (e : proj (S'.curve (x 0) s) = proj (S'.curve (x 1) t)) : proj (S'.curve (x 0) s) ∈
          ({proj (S'.curve (x 0) (σ 0)), proj (S'.curve (x 0) (σ 1))} : Set (ℝ × ℝ)) := by
      obtain ⟨i, rfl, -⟩ := h.unique s hs t ht e
      fin_cases i
      exacts [Or.inl rfl, Or.inr rfl]
    rintro c ⟨⟨p, hp, q, hq, hne, hpc, hqc⟩, hc⟩
    obtain ⟨i, s, hs, rfl⟩ := hpar hS' hp (hpc ▸ hc)
    obtain ⟨j, t, ht, rfl⟩ := hpar hS' hq (hqc ▸ hc)
    fin_cases i <;> fin_cases j
    · exact absurd (congrArg _ (h.injOn' 0 hs ht (hpc.trans hqc.symm))) hne
    · exact hpc ▸ key s t hs ht (hpc.trans hqc.symm)
    · exact hqc ▸ key t s ht hs (hqc.trans hpc.symm)
    · exact absurd (congrArg _ (h.injOn' 1 hs ht (hpc.trans hqc.symm))) hne
  refine ⟨a, b, agreeOutside 0 h.base hS hS', strand S x lo hi 0, strand S x lo hi 1,
    strand S' x lo hi 0, strand S' x lo hi 1, isStrandIn h.base hS 0, isStrandIn h.base hS 1,
    isStrandIn h.base.symm hS' 0, isStrandIn h.base.symm hS' 1, h0 0, h1 0, h0 1, h1 1, hcov hS,
    hcov hS', hdisj h.base, hdisj h.base.symm, ?_, _, _,
    fun e => h.lt.ne (h.injOn' 0 (hσ 0) (hσ 1) e), hcross, fun c hc => ?_⟩
  · rw [Set.disjoint_left]
    rintro c ⟨p, hp, q, hq, hne, hpc, hqc⟩ hc
    obtain ⟨i, s, hs, rfl⟩ := hpar hS hp (hpc ▸ hc)
    obtain ⟨j, t, ht, rfl⟩ := hpar hS hq (hqc ▸ hc)
    fin_cases i <;> fin_cases j
    · exact hne (congrArg _ (h.injOn 0 hs ht (hpc.trans hqc.symm)))
    · exact h.disjoint s hs t ht (hpc.trans hqc.symm)
    · exact h.disjoint t ht s hs (hqc.trans hpc.symm)
    · exact hne (congrArg _ (h.injOn 1 hs ht (hpc.trans hqc.symm)))
  · obtain ⟨i, rfl⟩ : ∃ i, c = proj (S'.curve (x 0) (σ i)) := by
      rw [hcross] at hc
      exact hc.elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
    rw [image_strand hlt, image_strand hlt]
    exact ⟨_, ⟨_, hσ i, rfl⟩, _, ⟨_, hτ i, rfl⟩, rfl, h.proj_eq i, h.front i⟩

/-- Two strands over a rectangle, the first in front of the second at every crossing, lie in two
layers. -/
theorem layered_of_crossings {a b : ℝ × ℝ} {α β : ℝ → ℝ × ℝ × ℝ} (hG : T.HasGenericProjection)
    (hα : InjOn α (Icc 0 1)) (hβ : InjOn β (Icc 0 1))
    (hT : T.carrier ∩ proj ⁻¹' rect a b = α '' Icc 0 1 ∪ β '' Icc 0 1)
    (hd : Disjoint (α '' Icc 0 1) (β '' Icc 0 1))
    (hc : ∀ c ∈ T.crossings ∩ rect a b, ∃ p ∈ α '' Icc 0 1, ∃ q ∈ β '' Icc 0 1, proj p = c ∧
      InFront p q) : Layered ![α, β] := by
  have hαβ {z : ℝ × ℝ × ℝ} (hz : z ∈ α '' Icc 0 1) (hz' : z ∈ β '' Icc 0 1) : False :=
    Set.disjoint_left.1 hd hz hz'
  have key {u v : ℝ × ℝ × ℝ} (hu : u ∈ α '' Icc 0 1 ∪ β '' Icc 0 1)
      (hv : v ∈ α '' Icc 0 1 ∪ β '' Icc 0 1) (hne : u ≠ v) (hp : proj u = proj v) :
      ∃ p ∈ α '' Icc 0 1, ∃ q ∈ β '' Icc 0 1, InFront p q ∧ (u = p ∧ v = q ∨ u = q ∧ v = p) := by
    have hu' := hT.superset hu
    have hv' := hT.superset hv
    obtain ⟨p, hpα, q, hqβ, hpu, hpq⟩ :=
      hc (proj u) ⟨⟨u, hu'.1, v, hv'.1, hne, rfl, hp.symm⟩, hu'.2⟩
    have hne' : p ≠ q := fun e => hαβ hpα (e ▸ hqβ)
    have hone {w : ℝ × ℝ × ℝ} (hw : w ∈ T.carrier) (hwp : proj w = proj p) : w = p ∨ w = q := by
      rcases hG.2.2 w hw p (hT.superset (Or.inl hpα)).1 q (hT.superset (Or.inr hqβ)).1 hwp hpq.1
        with h | h | h
      exacts [Or.inl h, absurd h hne', Or.inr h]
    refine ⟨p, hpα, q, hqβ, hpq, ?_⟩
    rcases hone hu'.1 hpu.symm with h1 | h1 <;>
      rcases hone hv'.1 (hp.symm.trans hpu.symm) with h2 | h2
    exacts [absurd (h1.trans h2.symm) hne, Or.inl ⟨h1, h2⟩, Or.inr ⟨h1, h2⟩,
      absurd (h1.trans h2.symm) hne]
  have hself {γ : ℝ → ℝ × ℝ × ℝ} (hγ : InjOn γ (Icc 0 1))
      (hm : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ α '' Icc 0 1 ∪ β '' Icc 0 1)
      (hn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ s ∈ α '' Icc 0 1 → γ t ∈ β '' Icc 0 1 →
        False) : InjOn (fun t => proj (γ t)) (Icc 0 1) := by
    intro s hs t ht e
    by_contra hst
    obtain ⟨p, hp, q, hq, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ :=
      key (hm s hs) (hm t ht) (fun e => hst (hγ hs ht e)) e
    · exact hn s hs t ht (h1 ▸ hp) (h2 ▸ hq)
    · exact hn t ht s hs (h2 ▸ hp) (h1 ▸ hq)
  refine ⟨fun j => ?_, fun i j hij s hs t ht e => ?_⟩
  · fin_cases j
    · exact hself hα (fun s hs => Or.inl ⟨s, hs, rfl⟩) fun s _ t ht _ h => hαβ ⟨t, ht, rfl⟩ h
    · exact hself hβ (fun s hs => Or.inr ⟨s, hs, rfl⟩) fun s hs t _ h _ => hαβ h ⟨s, hs, rfl⟩
  · have h01 : ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1 := by decide
    obtain ⟨rfl, rfl⟩ := h01 i j hij
    have hs' : α s ∈ α '' Icc 0 1 := ⟨s, hs, rfl⟩
    have ht' : β t ∈ β '' Icc 0 1 := ⟨t, ht, rfl⟩
    have e' : proj (α s) = proj (β t) := e
    change (α s).2.1 < (β t).2.1
    obtain ⟨p, hp, q, hq, hpq, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ :=
      key (Or.inl hs') (Or.inr ht') (fun h => hαβ hs' (h ▸ ht')) e'
    · rw [h1, h2]
      exact hpq.2
    · exact (hαβ hs' (h1 ▸ hq)).elim

/-- Numbers with opposite signs have a negative product. -/
theorem mul_neg_of_sign {u v : ℝ} (hu : u ≠ 0)
    (h : (SignType.sign v : ℤ) = -(SignType.sign u : ℤ)) : u * v < 0 := by
  rcases lt_or_gt_of_ne hu with hu | hu <;> rcases lt_trichotomy v 0 with hv | rfl | hv
  · rw [sign_neg hu, sign_neg hv] at h
    norm_num at h
  · rw [sign_neg hu, sign_zero] at h
    norm_num at h
  · exact mul_neg_of_neg_of_pos hu hv
  · exact mul_neg_of_pos_of_neg hu hv
  · rw [sign_pos hu, sign_zero] at h
    norm_num at h
  · rw [sign_pos hu, sign_pos hv] at h
    norm_num at h

/-- **The two tangles of a tangency move have parametrisations that differ by a pair of crossings in
two windows**, and the windows fill the rectangle of the move. -/
theorem exists_isBigonChange_of_addsBigon (h : AddsBigon T T') :
    ∃ (S S' : TangleB k l) (a b : ℝ × ℝ) (x : Fin 2 → Fin k ⊕ Fin l) (lo hi σ τ : Fin 2 → ℝ),
      SameImage S T ∧ SameImage S' T' ∧ Fills S a b x lo hi ∧ Fills S' a b x lo hi ∧
        IsBigonChange S S' x lo hi σ τ := by
  obtain ⟨a, b, hA, α, β, α', β', hα, hβ, hα', hβ', hα0, hα1, hβ0, hβ1, hT, hT', hd, hd', hcr,
    c₁, c₂, hne, hc, hover⟩ := h
  have hl : Layered ![α, β] := layered_of_crossings hA.2.2.1 hα.2.1 hβ.2.1 hT hd fun c hc' =>
    (Set.disjoint_left.1 hcr hc'.1 hc'.2).elim
  have hl' : Layered ![α', β'] := layered_of_crossings hA.2.2.2.1 hα'.2.1 hβ'.2.1 hT' hd' hover
  have hun {γ δ : ℝ → ℝ × ℝ × ℝ} : γ '' Icc 0 1 ∪ δ '' Icc 0 1 = ⋃ j, ![γ, δ] j '' Icc 0 1 := by
    ext p
    simp [Fin.exists_fin_two]
  obtain ⟨S, S', x, lo, hi, hS, hS', hR⟩ :=
    exists_windows (r := 2) (α := ![α, β]) (α' := ![α', β']) hA (Fin.forall_fin_two.2 ⟨hα, hβ⟩)
      (Fin.forall_fin_two.2 ⟨hα', hβ'⟩) (Fin.forall_fin_two.2 ⟨hα0, hβ0⟩)
      (Fin.forall_fin_two.2 ⟨hα1, hβ1⟩) hl hl' (hun ▸ hT) (hun ▸ hT')
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hcrS : Disjoint S.crossings (rect a b) := by rwa [crossings, hS.2.2]
  have hloc := hR.isLocalChange fun c hc' => (Set.disjoint_left.1 hcrS hc'.1 hc'.2).elim
  have hF := hR.fills
  have hF' := hR.fills'
  have himg' := hR.image_eq'
  have hcrS' : S'.crossings = T'.crossings := by simp only [crossings, hS'.2.2]
  have hmem {R : TangleB k l} (hR : Fills R a b x lo hi) (j : Fin 2) {t : ℝ}
      (ht : t ∈ Icc (lo j) (hi j)) : R.curve (x j) t ∈ R.carrier ∩ proj ⁻¹' rect a b :=
    hR.carrier_inter.superset (mem_iUnion.2 ⟨j, t, ht, rfl⟩)
  have hdis (s : ℝ) (hs : s ∈ Icc (lo 0) (hi 0)) (t : ℝ) (ht : t ∈ Icc (lo 1) (hi 1)) :
      proj (S.curve (x 0) s) ≠ proj (S.curve (x 1) t) := fun e =>
    hR.apart.ne 0 1 h01 s hs t ht (eq_of_proj_eq_of_disjoint_crossings hcrS (hmem hF 0 hs).1
      (hmem hF 1 ht).1 (hmem hF 0 hs).2 e)
  have hinj' (j : Fin 2) := injOn_of_layered hR.apart' hl' himg' j
  -- the parameters of the two crossings
  have hpar (c : ℝ × ℝ) (hc' : c ∈ T'.crossings ∩ rect a b) : ∃ s ∈ Icc (lo 0) (hi 0),
      ∃ t ∈ Icc (lo 1) (hi 1), proj (S'.curve (x 0) s) = c ∧ proj (S'.curve (x 1) t) = c := by
    obtain ⟨p, hp, q, hq, hpc, hpq⟩ := hover c hc'
    obtain ⟨s, hs, rfl⟩ := (himg' 0).superset hp
    obtain ⟨t, ht, rfl⟩ := (himg' 1).superset hq
    exact ⟨s, hs, t, ht, hpc, hpq.1.symm.trans hpc⟩
  have build {s₁ s₂ t₁ t₂ : ℝ} (hs₁ : s₁ ∈ Icc (lo 0) (hi 0)) (hs₂ : s₂ ∈ Icc (lo 0) (hi 0))
      (ht₁ : t₁ ∈ Icc (lo 1) (hi 1)) (ht₂ : t₂ ∈ Icc (lo 1) (hi 1))
      (e₁ : proj (S'.curve (x 0) s₁) = proj (S'.curve (x 1) t₁))
      (e₂ : proj (S'.curve (x 0) s₂) = proj (S'.curve (x 1) t₂)) (hlt : s₁ < s₂)
      (hall : ∀ s ∈ Icc (lo 0) (hi 0), ∀ t ∈ Icc (lo 1) (hi 1),
        proj (S'.curve (x 0) s) = proj (S'.curve (x 1) t) → s = s₁ ∧ t = t₁ ∨ s = s₂ ∧ t = t₂) :
      IsBigonChange S S' x lo hi ![s₁, s₂] ![t₁, t₂] := by
    have hm₁ := mem_Ioo_of_proj_eq hloc.symm hF' h01 hs₁ ht₁ e₁
    have hm₂ := mem_Ioo_of_proj_eq hloc.symm hF' h01 hs₂ ht₂ e₂
    have hT := transverse_arc hloc.generic' hR.apart' hF' h01
    refine ⟨hloc, injOn_of_layered hR.apart hl hR.image_eq, hdis, hinj',
      Fin.forall_fin_two.2 ⟨hm₁.1, hm₂.1⟩, Fin.forall_fin_two.2 ⟨hm₁.2, hm₂.2⟩, hlt,
      Fin.forall_fin_two.2 ⟨e₁, e₂⟩,
      fun s hs t ht e => ?_, Fin.forall_fin_two.2
        ⟨front_of_layered hl' himg' (by decide) hs₁ ht₁ e₁,
          front_of_layered hl' himg' (by decide) hs₂ ht₂ e₂⟩, ?_⟩
    · rcases hall s hs t ht e with h | h
      exacts [⟨0, h⟩, ⟨1, h⟩]
    · have hcross : A3.cross (arc hloc.symm.lt hF' 0) (arc hloc.symm.lt hF' 1) =
          {(s₁, t₁), (s₂, t₂)} := by
        ext ⟨s, t⟩
        constructor
        · rintro ⟨hs, ht, e⟩
          exact (hall s hs t ht e).imp (fun h => Prod.ext h.1 h.2) fun h => Prod.ext h.1 h.2
        · rintro (h | h) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exacts [⟨hs₁, ht₁, e₁⟩, ⟨hs₂, ht₂, e₂⟩]
      have hsgn := A3.lens_of_disjoint (isClosedDisc_rect hA.2.2.2.2.2.1) hT
        (endsApart_arc hloc.symm hF' h01) (sameEnds_arc hloc.symm hF' hF 0)
        (sameEnds_arc hloc.symm hF' hF 1)
        (Set.disjoint_left.2 fun p ⟨s, hs, es⟩ ⟨t, ht, et⟩ =>
          hdis s hs t ht (es.trans et.symm))
        (fun h => hlt.ne (congrArg Prod.fst h)) hcross
      rw [sgn_arc, sgn_arc] at hsgn
      have h1 := hT (s₁, t₁) ⟨hs₁, ht₁, e₁⟩
      rw [deriv_arc, deriv_arc] at h1
      exact mul_neg_of_sign h1 hsgn
  obtain ⟨s₁, hs₁, t₁, ht₁, es₁, et₁⟩ := hpar c₁ (hc.superset (Or.inl rfl))
  obtain ⟨s₂, hs₂, t₂, ht₂, es₂, et₂⟩ := hpar c₂ (hc.superset (Or.inr rfl))
  have hall (s : ℝ) (hs : s ∈ Icc (lo 0) (hi 0)) (t : ℝ) (ht : t ∈ Icc (lo 1) (hi 1))
      (e : proj (S'.curve (x 0) s) = proj (S'.curve (x 1) t)) :
      s = s₁ ∧ t = t₁ ∨ s = s₂ ∧ t = t₂ := by
    have hmem' : proj (S'.curve (x 0) s) ∈ T'.crossings ∩ rect a b :=
      hcrS' ▸ ⟨⟨_, (hmem hF' 0 hs).1, _, (hmem hF' 1 ht).1, hR.apart'.ne 0 1 h01 s hs t ht, rfl,
        e.symm⟩, (hmem hF' 0 hs).2⟩
    rcases hc.subset hmem' with h | h
    · exact Or.inl ⟨hinj' 0 hs hs₁ (h.trans es₁.symm),
        hinj' 1 ht ht₁ (e.symm.trans (h.trans et₁.symm))⟩
    · exact Or.inr ⟨hinj' 0 hs hs₂ (h.trans es₂.symm),
        hinj' 1 ht ht₂ (e.symm.trans (h.trans et₂.symm))⟩
  rcases lt_trichotomy s₁ s₂ with h | rfl | h
  · exact ⟨S, S', a, b, x, lo, hi, _, _, hS, hS', hF, hF',
      build hs₁ hs₂ ht₁ ht₂ (es₁.trans et₁.symm) (es₂.trans et₂.symm) h hall⟩
  · exact absurd (es₁.symm.trans es₂) hne
  · exact ⟨S, S', a, b, x, lo, hi, _, _, hS, hS', hF, hF',
      build hs₂ hs₁ ht₂ ht₁ (es₂.trans et₂.symm) (es₁.trans et₁.symm) h
        fun s hs t ht e => (hall s hs t ht e).symm⟩

/-- Whether one tangle is another one with a strand pushed over another depends only on the images
of the two tangles. -/
theorem addsBigon_congr (hT : SameImage S T) (hT' : SameImage S' T') (h : AddsBigon S S') :
    AddsBigon T T' := by
  obtain ⟨hw, hh, hc⟩ := hT
  obtain ⟨hw', hh', hc'⟩ := hT'
  obtain ⟨a, b, ⟨h1, h2, hG, hG', hab, hne, hout⟩, h⟩ := h
  refine ⟨a, b, ⟨by rw [← hw, ← hw', h1], by rw [← hh, ← hh', h2],
    hasGenericProjection_of_carrier_eq hw hh hc hG,
    hasGenericProjection_of_carrier_eq hw' hh' hc' hG', by rwa [← hw, ← hh], hne,
    by rwa [← hc, ← hc']⟩, ?_⟩
  simpa only [crossings, hc, hc'] using h

/-- **The second Reidemeister move and pairs of crossings in windows.**  Two tangles are related by
a tangency move exactly when their images have parametrisations of which one is the other with a
pair of crossings of two windows, and the windows fill a rectangle. -/
theorem isTangencyMove_iff_exists_isBigonChange :
    IsTangencyMove T T' ↔ ∃ (S S' : TangleB k l) (a b : ℝ × ℝ) (x : Fin 2 → Fin k ⊕ Fin l)
      (lo hi σ τ : Fin 2 → ℝ), SameImage S T ∧ SameImage S' T' ∧ Fills S a b x lo hi ∧
        Fills S' a b x lo hi ∧
          (IsBigonChange S S' x lo hi σ τ ∨ IsBigonChange S' S x lo hi σ τ) := by
  constructor
  · rintro (h | h)
    · obtain ⟨S, S', a, b, x, lo, hi, σ, τ, h1, h2, h3, h4, h⟩ :=
        exists_isBigonChange_of_addsBigon h
      exact ⟨S, S', a, b, x, lo, hi, σ, τ, h1, h2, h3, h4, Or.inl h⟩
    · obtain ⟨S, S', a, b, x, lo, hi, σ, τ, h1, h2, h3, h4, h⟩ :=
        exists_isBigonChange_of_addsBigon h
      exact ⟨S', S, a, b, x, lo, hi, σ, τ, h2, h1, h4, h3, Or.inr h⟩
  · rintro ⟨S, S', a, b, x, lo, hi, σ, τ, h1, h2, h3, h4, h | h⟩
    · exact Or.inl (addsBigon_congr h1 h2 (addsBigon_of_isBigonChange h h3 h4))
    · exact Or.inr (addsBigon_congr h2 h1 (addsBigon_of_isBigonChange h h4 h3))

end Published3.Links.BigonChange
