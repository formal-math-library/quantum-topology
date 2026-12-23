/-
Matched data on the cuts of cappings.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.Cut
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.DatumCoord
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.SeamCoord
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Counts
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.PushEq

/-!
# Matched data on the cuts of cappings

In a splitting let some pieces have one end each, always on the second sides of seams.  Matched
data of the others, of one strength and with the periods of one class, give coordinates of these
ends which carry the class, so if those pieces have data with any such coordinates the cut has
matched data extending the given ones.  The solid tori of a capping are such pieces, with or
without a gluing before it.

## Main results

* `SeibergWitten.TorsionSide.TorusSplit.IsLinear.exists_isMatched`: the data.
* `SeibergWitten.TorsionSide.Comparison.Capping.exists_matched_data`: for a capping.
* `SeibergWitten.TorsionSide.Comparison.Capping.exists_matched_glueData`: for a gluing followed by a
  capping.
-/

open scoped Manifold ContDiff
open Set Function Module Manifold SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide

namespace TorusSplit.IsLinear

variable {E : TorusManifold} {κ : Type} {Q : κ → TorusManifold} {S : TorusSplit E Q}
  {e : ∀ a, Fin 3 → (Q a).Field}
  (he : ∀ a, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e a) univ)
  {n : κ → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (Q a).H} {x : ∀ a, Fin (n a) → ℝ}

/-- **Matched data extending given ones to pieces with one end on second sides.** -/
theorem exists_isMatched (hS : S.IsLinear) (hE : E.numEnds = 0)
    (ho : ∀ a z, (((he a).toBasisAt (mem_univ z)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = (Q a).orientation.toFun z)
    (Λ : E.H →+ ℝ) (hx : ∀ a g, (b a).constr ℤ (x a) g = Λ (S.inclH a g)) (s : Set κ)
    (hone : ∀ a ∈ s, ∃ i : Fin (Q a).numEnds, ∀ i', i' = i)
    (hfirst : ∀ k, (S.side (.inl (k, false))).1 ∉ s)
    {r : ℝ} (d₀ : ∀ a, a ∉ s → (Q a).Data (b a)) (hr : ∀ a h, (d₀ a h).strength = r)
    (hper : ∀ a h, (d₀ a h).periods = x a)
    (hd₀ : ∀ k (h : (S.side (.inl (k, true))).1 ∉ s) (y : Fin 3 → ℝ),
      S.seamMap k
          (torusCover ((d₀ _ (hfirst k)).endCoord (S.side (.inl (k, false))).2 y)).1 =
        (torusCover ((d₀ _ h).endCoord (S.side (.inl (k, true))).2 (seamFlip y))).1)
    (hdatum : ∀ a ∈ s, ∀ i A, (Q a).IsClassCoord (he a) (b a) (x a) i A →
      ∃ d : (Q a).Data (b a), d.periods = x a ∧ d.strength = r ∧ d.endCoord i = A) :
    ∃ d : ∀ a, (Q a).Data (b a), (∀ a h, d a = d₀ a h) ∧ (∀ a, (d a).periods = x a) ∧
      (S.toCut hE).IsMatched d r := by
  classical
  have hex : ∀ a ∈ s, ∃ d : (Q a).Data (b a), d.periods = x a ∧ d.strength = r ∧
      ∀ k i, S.side (.inl (k, true)) = ⟨a, i⟩ → ∀ y, S.seamMap k
          (torusCover ((d₀ _ (hfirst k)).endCoord (S.side (.inl (k, false))).2 y)).1 =
        (torusCover (d.endCoord i (seamFlip y))).1 := by
    intro a ha
    obtain ⟨i₀, hi₀⟩ := hone a ha
    obtain ⟨⟨k, c⟩ | o, hk⟩ := S.side.surjective ⟨a, i₀⟩
    swap
    · exact (Fin.cast hE o).elim0
    cases c
    · exact absurd (congrArg Sigma.fst hk ▸ ha) (hfirst k)
    have key : ∀ τ, S.side (.inl (k, true)) = τ → ∃ A,
        (Q τ.1).IsClassCoord (he τ.1) (b τ.1) (x τ.1) τ.2 A ∧
          ∀ y, S.seamMap k
              (torusCover ((d₀ _ (hfirst k)).endCoord (S.side (.inl (k, false))).2 y)).1 =
            (torusCover (A (seamFlip y))).1 := by
      intro τ hτ
      subst hτ
      have hC := (d₀ _ (hfirst k)).isClassCoord_endCoord (he _) (ho _)
        (S.side (.inl (k, false))).2
      rw [hper] at hC
      obtain ⟨A, hA, hrel, -⟩ := hC.exists_seam (S.isLocalDiffeomorph_incl _) (S.preserves_incl _)
        (S.isLocalDiffeomorph_incl _) (S.preserves_incl _) (hS k) (S.incl_seam k) (ho _) (he _)
        (ho _) Λ (hx _) (hx _)
      exact ⟨A, hA, hrel⟩
    obtain ⟨A, hA, hrel⟩ := key _ hk
    obtain ⟨d, hd, hdr, hdA⟩ := hdatum a ha i₀ A hA
    refine ⟨d, hd, hdr, fun l i hl y => ?_⟩
    obtain rfl := hi₀ i
    obtain rfl : l = k :=
      (Prod.mk.injEq _ _ _ _).mp (Sum.inl_injective (S.side.injective (hl.trans hk.symm))) |>.1
    rw [hdA]
    exact hrel y
  choose d₁ hd₁p hd₁r hd₁ using hex
  set d : ∀ a, (Q a).Data (b a) := fun a => if h : a ∈ s then d₁ a h else d₀ a h with hd
  have hout : ∀ a h, d a = d₀ a h := fun a h => dif_neg h
  refine ⟨d, hout, fun a => ?_, S.isMatched_toCut hE (fun a => ?_) fun k y => ?_⟩
  · by_cases h : a ∈ s
    · rw [show d a = d₁ a h from dif_pos h, hd₁p a h]
    · rw [hout a h, hper a h]
  · by_cases h : a ∈ s
    · rw [show d a = d₁ a h from dif_pos h, hd₁r a h]
    · rw [hout a h, hr a h]
  · show S.seamMap k (torusCover ((d _).endCoord (S.side (.inl (k, false))).2 y)).1 =
      (torusCover ((d _).endCoord (S.side (.inl (k, true))).2 (seamFlip y))).1
    rw [hout _ (hfirst k)]
    by_cases h : (S.side (.inl (k, true))).1 ∈ s
    · rw [show d _ = d₁ _ h from dif_pos h]
      exact hd₁ _ h k _ rfl y
    · rw [hout _ h]
      exact hd₀ k h y

end TorusSplit.IsLinear

namespace Comparison.Capping

variable {K : Comparison} (T : ∀ {E M : K.Piece} (f : K.Fill E M), FillingTorus f.filling)

/-- A solid torus of a capping has one end. -/
theorem exists_torus_end :
    ∀ {E : K.Piece} (c : Capping E) (j : c.Tori),
      ∃ i : Fin (c.torus T j).numEnds, ∀ i', i' = i
  | _, nil _ => fun j => j.elim
  | _, cons f c => fun j => match j with
    | .inl _ => ⟨(T f).slot, (T f).eq_slot⟩
    | .inr j => exists_torus_end c j

/-- In the splitting of a capping the piece is on the first side of every seam and a solid torus
on the second. -/
theorem side_split_fst :
    ∀ {E : K.Piece} (c : Capping E) (k : Fin (c.split T).numSeams),
      ((c.split T).side (.inl (k, false))).1 = none ∧
        ∃ j, ((c.split T).side (.inl (k, true))).1 = some j
  | _, nil _ => fun k => k.elim0
  | _, cons f c => fun k => by
    obtain ⟨k | k, rfl⟩ := finSumFinEquiv.surjective k
    · exact ⟨(TorusSplit.refine_side_fst_new (split T c) (T f).gluing.split k false).trans rfl,
        .inl (), (TorusSplit.refine_side_fst_new (split T c) (T f).gluing.split k true).trans rfl⟩
    · obtain ⟨hn, j, hj⟩ := side_split_fst c k
      obtain ⟨i, hi⟩ :=
        TorusSplit.exists_refine_side_fst_old_none (split T c) (T f).gluing.split hn
      refine ⟨hi.trans ?_, .inr j,
        TorusSplit.refine_side_fst_old_some (split T c) (T f).gluing.split hj⟩
      have houter : ((T f).gluing.split.side (.inr i)).1 = none := by
        generalize hσ : (T f).gluing.split.side (.inr i) = σ
        obtain ⟨_ | ⟨⟩, i'⟩ := σ
        · rfl
        · obtain rfl := (T f).eq_slot i'
          have hs : (T f).gluing.split.side (.inl ((⟨0, Nat.one_pos⟩ : Fin 1), true)) =
              ⟨some (), (T f).slot⟩ := rfl
          exact absurd ((T f).gluing.split.side.injective (hσ.trans hs.symm)) Sum.inr_ne_inl
      rw [houter]
      rfl

variable (hT : ∀ {E M : K.Piece} (f : K.Fill E M) a b,
  (T f).seamMap (a * b) = (T f).seamMap a * (T f).seamMap b)
include hT

/-- **Matched data on the cut of a capping**, from a datum of the piece and data of the solid
tori in all coordinates which carry the class. -/
theorem exists_matched_data {E : K.Piece} (c : Capping E) {β : c.closed.manifold.H →+ ℤ} {r₀ : ℝ}
    (d₀ : E.manifold.Data E.manifold.basisH)
    (hd₀ : d₀.periods = r₀ • intClass E.manifold.basisH (β.comp c.incl))
    {e : ∀ a, Fin 3 → (TorusManifold.headed E.manifold (c.torus T) a).Field}
    (he : ∀ a, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e a) univ)
    (ho : ∀ a z, (((he a).toBasisAt (mem_univ z)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        (TorusManifold.headed E.manifold (c.torus T) a).orientation.toFun z)
    (hdatum : ∀ j i A, (c.torus T j).IsClassCoord (he (some j)) (c.torus T j).basisH
      (r₀ • intClass (c.torus T j).basisH
        (β.comp (TorusManifold.mapH ((c.cut T).incl (some j))))) i A →
      ∃ d : (c.torus T j).Data (c.torus T j).basisH,
        d.periods = r₀ • intClass (c.torus T j).basisH
            (β.comp (TorusManifold.mapH ((c.cut T).incl (some j)))) ∧
          d.strength = d₀.strength ∧ d.endCoord i = A) :
    ∃ d : ∀ a, (TorusManifold.headed E.manifold (c.torus T) a).Data
        (TorusManifold.headed E.manifold (c.torus T) a).basisH,
      d none = d₀ ∧
      (∀ a, (d a).periods = r₀ • intClass (TorusManifold.headed E.manifold (c.torus T) a).basisH
        (β.comp (TorusManifold.mapH ((c.cut T).incl a)))) ∧
      (c.cut T).IsMatched d d₀.strength := by
  obtain ⟨d, hd, hp, hm⟩ := (c.isLinear_split T hT).exists_isMatched he c.numEnds_closed ho
    (r₀ • (Int.castAddHom ℝ).comp β)
    (b := fun a => (TorusManifold.headed E.manifold (c.torus T) a).basisH)
    (x := fun a => r₀ • intClass (TorusManifold.headed E.manifold (c.torus T) a).basisH
      (β.comp (TorusManifold.mapH ((c.cut T).incl a))))
    (fun a g => constr_smul_intClass _ r₀ _ g) (range some)
    (fun a ha => by
      obtain ⟨j, rfl⟩ := ha
      exact c.exists_torus_end T j)
    (fun k => by
      rw [(c.side_split_fst T k).1]
      exact fun ⟨_, h⟩ => Option.some_ne_none _ h)
    (r := d₀.strength)
    (fun a ha => match a, ha with
      | none, _ => d₀
      | some j, ha => absurd ⟨j, rfl⟩ ha)
    (fun a ha => by
      rcases a with _ | j
      · rfl
      · exact absurd ⟨j, rfl⟩ ha)
    (fun a ha => by
      rcases a with _ | j
      · refine hd₀.trans ?_
        rw [c.mapH_cut_none T]
        rfl
      · exact absurd ⟨j, rfl⟩ ha)
    (fun k h => absurd ((c.side_split_fst T k).2.elim fun j hj => ⟨j, hj.symm⟩) h)
    (fun a ha => by
      obtain ⟨j, rfl⟩ := ha
      exact hdatum j)
  exact ⟨d, hd none fun ⟨_, h⟩ => Option.some_ne_none _ h, hp, hm⟩

variable {E₁ E₂ M : K.Piece} (f : K.Glue E₁ E₂ M) (c : Capping M)

/-- **Matched data on the cut of a gluing followed by a capping**, from matched data of the
factors and data of the solid tori in all coordinates which carry the class. -/
theorem exists_matched_glueData (hf : f.gluing.IsLinear) {β : c.closed.manifold.H →+ ℤ} {r₀ r : ℝ}
    (d₁ : E₁.manifold.Data E₁.manifold.basisH) (d₂ : E₂.manifold.Data E₂.manifold.basisH)
    (hd₁ : d₁.periods = r₀ • intClass E₁.manifold.basisH
      ((β.comp c.incl).comp f.gluing.inclH₁))
    (hd₂ : d₂.periods = r₀ • intClass E₂.manifold.basisH
      ((β.comp c.incl).comp f.gluing.inclH₂))
    (hr₁ : d₁.strength = r) (hr₂ : d₂.strength = r)
    (hflip : ∀ (k : Fin f.gluing.numSeams) (y : Fin 3 → ℝ),
      f.gluing.seamMap k (torusCover (d₁.endCoord (f.gluing.slot₁ k) y)).1 =
        (torusCover (d₂.endCoord (f.gluing.slot₂ k) (seamFlip y))).1)
    {e : ∀ a, Fin 3 → (TorusManifold.headed E₁.manifold
      (Sum.elim (fun _ : Unit => E₂.manifold) (c.torus T)) a).Field}
    (he : ∀ a, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e a) univ)
    (ho : ∀ a z, (((he a).toBasisAt (mem_univ z)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        (TorusManifold.headed E₁.manifold
          (Sum.elim (fun _ : Unit => E₂.manifold) (c.torus T)) a).orientation.toFun z)
    (hdatum : ∀ j i A, (c.torus T j).IsClassCoord (he (some (.inr j))) (c.torus T j).basisH
      (r₀ • intClass (c.torus T j).basisH
        (β.comp (TorusManifold.mapH ((c.glueCut T f).incl (some (.inr j)))))) i A →
      ∃ d : (c.torus T j).Data (c.torus T j).basisH,
        d.periods = r₀ • intClass (c.torus T j).basisH
            (β.comp (TorusManifold.mapH ((c.glueCut T f).incl (some (.inr j))))) ∧
          d.strength = r ∧ d.endCoord i = A) :
    ∃ d : ∀ a, (TorusManifold.headed E₁.manifold
        (Sum.elim (fun _ : Unit => E₂.manifold) (c.torus T)) a).Data
        (TorusManifold.headed E₁.manifold
          (Sum.elim (fun _ : Unit => E₂.manifold) (c.torus T)) a).basisH,
      d none = d₁ ∧ d (some (.inl ())) = d₂ ∧
      (∀ a, (d a).periods = r₀ • intClass (TorusManifold.headed E₁.manifold
          (Sum.elim (fun _ : Unit => E₂.manifold) (c.torus T)) a).basisH
        (β.comp (TorusManifold.mapH ((c.glueCut T f).incl a)))) ∧
      (c.glueCut T f).IsMatched d r := by
  set s : Set (Option (Unit ⊕ c.Tori)) := range fun j => some (.inr j)
  have hnone : none ∉ s := fun ⟨_, h⟩ => Option.some_ne_none _ h
  have hinl : ∀ u, some (Sum.inl u) ∉ s := fun u ⟨j, h⟩ =>
    Sum.inr_ne_inl (Option.some_injective _ h)
  have hmap : ∀ a : Option Unit, a.map Sum.inl ∉ s
    | none => hnone
    | some u => hinl u
  let dd : ∀ a, a ∉ s → (TorusManifold.headed E₁.manifold
      (Sum.elim (fun _ : Unit => E₂.manifold) (c.torus T)) a).Data
      (TorusManifold.headed E₁.manifold
        (Sum.elim (fun _ : Unit => E₂.manifold) (c.torus T)) a).basisH := fun a ha =>
    match a, ha with
    | none, _ => d₁
    | some (.inl _), _ => d₂
    | some (.inr j), ha => absurd ⟨j, rfl⟩ ha
  obtain ⟨d, hd, hp, hm⟩ :=
    ((c.isLinear_split T hT).refine hf.split : (c.glueSplit T f).IsLinear).exists_isMatched he
    c.numEnds_closed ho (r₀ • (Int.castAddHom ℝ).comp β)
    (b := fun a => (TorusManifold.headed E₁.manifold
      (Sum.elim (fun _ : Unit => E₂.manifold) (c.torus T)) a).basisH)
    (x := fun a => r₀ • intClass (TorusManifold.headed E₁.manifold
        (Sum.elim (fun _ : Unit => E₂.manifold) (c.torus T)) a).basisH
      (β.comp (TorusManifold.mapH ((c.glueCut T f).incl a))))
    (fun a g => constr_smul_intClass _ r₀ _ g) s
    (fun a ha => by
      obtain ⟨j, rfl⟩ := ha
      exact c.exists_torus_end T j)
    (fun k => by
      obtain ⟨k | k, rfl⟩ := finSumFinEquiv.surjective k
      · exact (TorusSplit.refine_side_fst_new (c.split T) f.gluing.split k false).symm ▸ hmap _
      · obtain ⟨i, hi⟩ := TorusSplit.exists_refine_side_fst_old_none (c.split T) f.gluing.split
          (c.side_split_fst T k).1
        exact hi.symm ▸ hmap _)
    (r := r) dd
    (fun a ha => by
      rcases a with _ | u | j
      exacts [hr₁, hr₂, absurd ⟨j, rfl⟩ ha])
    (fun a ha => by
      rcases a with _ | u | j
      · refine hd₁.trans ?_
        rw [c.mapH_glueCut_none T f]
        rfl
      · refine hd₂.trans ?_
        rw [c.mapH_glueCut_inl T f]
        rfl
      · exact absurd ⟨j, rfl⟩ ha)
    (fun k h y => by
      obtain ⟨k | k, rfl⟩ := finSumFinEquiv.surjective k
      · have hmapk : ((c.split T).refine f.gluing.split).seamMap (finSumFinEquiv (.inl k)) =
            f.gluing.seamMap k := by
          show Sum.elim f.gluing.seamMap (c.split T).seamMap
            (finSumFinEquiv.symm (finSumFinEquiv (.inl k))) = _
          rw [Equiv.symm_apply_apply]
          rfl
        obtain ⟨hs₁, hs₂⟩ := f.gluing.refine_split_side (c.split T) k
        have key : ∀ σ τ : Σ a, Fin (TorusManifold.headed E₁.manifold
              (Sum.elim (fun _ : Unit => E₂.manifold) (c.torus T)) a).numEnds,
            σ = ⟨none, f.gluing.slot₁ k⟩ → τ = ⟨some (.inl ()), f.gluing.slot₂ k⟩ →
            ∀ h₁ h₂, f.gluing.seamMap k (torusCover ((dd σ.1 h₁).endCoord σ.2 y)).1 =
              (torusCover ((dd τ.1 h₂).endCoord τ.2 (seamFlip y))).1 := by
          rintro σ τ rfl rfl h₁ h₂
          exact hflip k y
        exact (DFunLike.congr_fun hmapk _).trans (key _ _ hs₁ hs₂ _ h)
      · obtain ⟨j, hj⟩ := (c.side_split_fst T k).2
        exact absurd ⟨j, (TorusSplit.refine_side_fst_old_some (c.split T) f.gluing.split hj).symm⟩
          h)
    (fun a ha => by
      obtain ⟨j, rfl⟩ := ha
      exact hdatum j)
  exact ⟨d, hd none hnone, hd _ (hinl ()), hp, hm⟩

end Comparison.Capping

end SeibergWitten.TorsionSide

end
