/-
Composites of steps moved by diffeomorphisms, off a set, and to another side.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.Loops

/-!
# Moved composites of steps

Diffeomorphisms carry composites of steps along. A composite of bends off a set is one off a
neighbourhood of the set, and after a diffeomorphism at rest near the set it is one off a core of
the side as well. The same bends are made on every other side that differs from the given one only
in the set.

## Main results

* `RefinedNotions.SignedNaturality.exists_isCompositeOff_carry`: composites are carried along.
* `RefinedNotions.SignedNaturality.exists_isOpen_isBendComposite`: bends off a neighbourhood.
* `RefinedNotions.SignedNaturality.exists_isBendComposite_union`: bends off a core.
* `RefinedNotions.SignedNaturality.exists_isBendComposite_other`: the same bends of another side.
-/

open CategoryTheory Set Metric Filter Function Canon Canon.BirthModel FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality Bridge.Stable
open scoped Manifold ContDiff Topology

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {K A Q : Set X.carrier} {P : BasedSide X → Prop} {U V W V' W' D : BasedSide X}
  {d : BasedDiffeomorphism X X}

/-- Near the image of a point at which a diffeomorphism rests, the carried one rests. -/
private theorem eventually_conj_eq {e : BasedDiffeomorphism X X} {x : X.carrier}
    (h : ∀ᶠ y in 𝓝 x, e y = y) : ∀ᶠ y in 𝓝 (d x), d (e (d.inv y)) = y := by
  have h1 : Tendsto d.inv (𝓝 (d x)) (𝓝 x) :=
    d.inv.toDiffeomorph.continuous.tendsto' _ _ (d.inv_apply_apply x)
  filter_upwards [h1.eventually h] with y hy
  rw [hy, d.apply_inv_apply]

/-- **Composites of steps are carried along** by diffeomorphisms. -/
theorem exists_isCompositeOff_carry (hn : S.IsNatural) (hd : d.IsIsotopicToId)
    (hV : d.toDiffeomorph '' V.carrier = V'.carrier)
    (hW : d.toDiffeomorph '' W.carrier = W'.carrier) {φ : S.obj V ≅ S.obj W}
    (h : S.IsCompositeOff P K φ) : ∃ φ' : S.obj V' ≅ S.obj W',
      S.IsCompositeOff (fun _ => True) (d.toDiffeomorph '' K) φ' ∧
        φ ≪≫ S.carry d hd hW = S.carry d hd hV ≪≫ φ' := by
  induction h generalizing V' W' with
  | refl V _ =>
    obtain rfl := BasedSide.ext (hV.symm.trans hW)
    exact ⟨Iso.refl _, .refl _ trivial, by rw [Iso.refl_trans, Iso.trans_refl]⟩
  | @carry V W e he _ _ h hK =>
    set e' := d.comp (e.comp d.inv)
    have he' : e'.IsIsotopicToId :=
      isIsotopicToId_comp (isIsotopicToId_comp (isIsotopicToId_inv hd) he) hd
    have hdW : (d.comp e).toDiffeomorph '' V.carrier = W'.carrier :=
      (image_comp d e V.carrier).trans ((congrArg _ h).trans hW)
    have heV : e'.toDiffeomorph '' V'.carrier = W'.carrier := by
      rw [← hV, ← hdW]
      exact (image_image _ _ _).trans
        (image_congr fun x _ => congrArg (fun y => d (e y)) (d.inv_apply_apply x))
    refine ⟨S.carry e' he' heV, .carry e' he' trivial trivial heV ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact eventually_conj_eq (hK x hx)
    · exact (S.carry_trans e d (d.comp e) he hd (isIsotopicToId_comp he hd) h hW (fun _ => rfl)
        hdW).trans (S.carry_trans d e' (d.comp e) hd he' _ hV heV
          (fun x => (congrArg (fun y => d (e y)) (d.inv_apply_apply x)).symm) hdW).symm
  | @bend V W ψ β _ _ hψ hw hK hβ =>
    obtain ⟨β', h1, h2, h3⟩ := exists_isBend_movedChart hn hψ hw hβ hd hV hW
    refine ⟨β', .bend trivial trivial h1 (fun h => hw ?_) (disjoint_right.2 ?_) h2, h3⟩
    · rwa [mem_movedChart_source, d.inv.map_basepoint] at h
    · rintro _ ⟨x, hx, rfl⟩ h
      rw [mem_movedChart_source] at h
      exact disjoint_right.1 hK hx (by rwa [show d.inv (d.toDiffeomorph x) = x from
        d.inv_apply_apply x] at h)
  | @symm V W φ _ ih =>
    obtain ⟨φ', h1, h2⟩ := ih hW hV
    refine ⟨φ'.symm, h1.symm, ?_⟩
    rw [← Iso.trans_refl (φ.symm ≪≫ _), ← Iso.self_symm_id φ', ← Iso.trans_assoc (_ ≪≫ _),
      Iso.trans_assoc φ.symm, ← h2, ← Iso.trans_assoc φ.symm, Iso.symm_self_id, Iso.refl_trans]
  | @trans V₁ V₂ V₃ φ φ' _ _ ih ih' =>
    obtain ⟨χ, h1, h2⟩ := ih hV (W' := V₂.image d) rfl
    obtain ⟨χ', h1', h2'⟩ := ih' (V' := V₂.image d) rfl hW
    exact ⟨χ ≪≫ χ', h1.trans h1', by
      rw [Iso.trans_assoc, h2', ← Iso.trans_assoc, h2, Iso.trans_assoc]⟩

/-- A composite of bends off a set is one off each smaller set. -/
theorem isBendComposite_mono {N : Set X.carrier} (hKN : K ⊆ N) {s : S.obj U ≅ S.obj V}
    (hs : IsBendComposite S N U s) : IsBendComposite S K U s := by
  induction hs with
  | refl => exact .refl
  | bend _ hψ hw hK hχ ih => exact ih.bend hψ hw (hK.mono_right hKN) hχ

/-- A composite of bends is one of steps. -/
theorem isCompositeOff_of_isBendComposite {s : S.obj U ≅ S.obj V} (hs : IsBendComposite S K U s) :
    S.IsCompositeOff (fun _ => True) K s := by
  induction hs with
  | refl => exact .refl _ trivial
  | bend _ hψ hw hK hχ ih => exact ih.trans (.bend trivial trivial hψ hw hK hχ)

/-- **A composite of bends off a set** is one off a neighbourhood of the set. -/
theorem exists_isOpen_isBendComposite (hn : S.IsNatural) {s : S.obj U ≅ S.obj V}
    (hs : IsBendComposite S K U s) : ∃ N, IsOpen N ∧ K ⊆ N ∧ IsBendComposite S N U s := by
  induction hs with
  | refl => exact ⟨univ, isOpen_univ, subset_univ _, .refl⟩
  | @bend V W φ χ ψ _ hψ hw hK hχ ih =>
    obtain ⟨N, hN, hKN, hs⟩ := ih
    obtain ⟨r, hr, hrt⟩ := exists_closedBall_subset_target hψ.closedBall_subset (by norm_num)
    have h₁ := hψ.restr (closedBall_subset_restr_target hψ.closedBall_subset hr)
    refine ⟨N ∩ (ψ.symm '' closedBall 0 r)ᶜ, hN.inter
      (isClosed_symm_image_closedBall hrt).isOpen_compl, fun x hx => ⟨hKN hx, ?_⟩, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact disjoint_left.1 hK (ψ.map_target (hrt hy)) hx
    · exact (isBendComposite_mono inter_subset_left hs).bend h₁ (fun h => hw h.1)
        (disjoint_left.2 fun x hx hxN => hxN.2 (restr_source_subset r hx))
          (hn.isBend_restr hψ hw hχ (ψ.isOpen_inter_preimage isOpen_ball) h₁)

/-- **The balls of bends are moved off a set** that meets the boundary of the side in the basepoint
only. -/
theorem exists_isBendComposite_union (hn : S.IsNatural) (hw : X.basepoint ∈ K) (hA : IsClosed A)
    (hAU : frontier U.carrier ∩ A ⊆ {X.basepoint}) {s : S.obj U ≅ S.obj V}
    (hs : IsBendComposite S K U s) : ∃ (V' : BasedSide X) (s' : S.obj U ≅ S.obj V'),
      IsBendComposite S (K ∪ A) U s' ∧ AgreeOff K s s' := by
  induction hs with
  | refl => exact ⟨U, _, .refl, .refl hn _⟩
  | bend _ hψ _ hK hχ ih =>
    obtain ⟨V', s', hs', h⟩ := ih
    obtain ⟨W', β, ⟨ψ, hψ, hψK, hβ⟩, h'⟩ := h.exists_bend hn hw ⟨_, hψ, hK, hχ⟩
    have hwψ := disjoint_right.1 hψK hw
    have h0 : (0 : Space) ∈ ψ.target := hψ.closedBall_subset (mem_closedBall_self (by norm_num))
    have h0s := ψ.map_target h0
    have h0A : ψ.symm 0 ∈ Aᶜ := fun h0A => by
      have h1 : ψ.symm 0 ∈ frontier V'.carrier ∩ (K ∪ A) := ⟨(mem_frontier_iff_flat
        hψ.mem_maximalAtlas (fun x hx => (hψ.mem_iff x hx).1) h0s).2
          (by rw [ψ.right_inv h0]; simp [flat]), .inr h0A⟩
      rw [hs'.frontier_inter_eq] at h1
      exact hwψ (mem_singleton_iff.1 (hAU ⟨h1.1, h0A⟩) ▸ h0s)
    obtain ⟨d, hd, hdA⟩ := exists_isSlide_shrink hw hψ.mem_maximalAtlas hψK
      (by norm_num : (0 : ℝ) ≤ 128) hψ.closedBall_subset (fun x hx => (hψ.mem_iff x hx).1)
      (hA.isOpen_compl.mem_nhds h0A)
    have hdi := hd.isIsotopicToId
    obtain ⟨β', h1, h2, h3⟩ := exists_isBend_movedChart hn hψ hwψ hβ hdi hd.image_eq
      (W' := W'.image d) rfl
    rw [hd.carry_eq hn, Iso.refl_trans] at h3
    have h4 : Disjoint (movedChart d ψ).source K := disjoint_movedChart hd.eventually_eq hψK
    have h5 := isBendIn_restr h1 hA.isOpen_compl (by
      rintro _ ⟨y, hy, rfl⟩
      exact hdA ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
    refine ⟨W'.image d, s' ≪≫ β', hs'.tail (.inl hw) ⟨_, h5, disjoint_union_right.2
      ⟨h4.mono_left fun x hx => hx.1, disjoint_left.2 fun x hx => interior_subset hx.2⟩,
        hn.isBend_restr h1 (disjoint_right.1 h4 hw) h2 hA.isOpen_compl h5⟩, h'.trans ?_⟩
    exact ⟨d, hdi, rfl, hd.eventually_eq, by rw [Iso.trans_assoc, h3]⟩

/-- **The same bends are made of another side** that differs from the given one only in a part of
the set at rest. -/
theorem exists_isBendComposite_other (hQ : Q ⊆ K) (hD : ∀ x ∉ Q, x ∈ D.carrier ↔ x ∈ U.carrier)
    {s : S.obj U ≅ S.obj V} (hs : IsBendComposite S K U s) :
    ∃ (V' : BasedSide X) (s' : S.obj D ≅ S.obj V'), IsBendComposite S K D s' ∧
      (∀ x ∈ K, x ∈ V'.carrier ↔ x ∈ D.carrier) ∧ ∀ x ∉ Q, x ∈ V'.carrier ↔ x ∈ V.carrier := by
  classical
  induction hs with
  | refl => exact ⟨D, _, .refl, fun _ _ => .rfl, hD⟩
  | @bend V W φ χ ψ _ hψ hw hK hχ ih =>
    obtain ⟨V', s', hs', h1, h2⟩ := ih
    set B : Set X.carrier := {x | if x ∈ ψ.source then x ∈ W.carrier else x ∈ V'.carrier}
    have hB : ∀ x ∈ ψ.source, (x ∈ B ↔ x ∈ W.carrier) := fun x hx => by simp [B, hx]
    have hB' : ∀ x ∉ ψ.source, (x ∈ B ↔ x ∈ V'.carrier) := fun x hx => by simp [B, hx]
    have hBψ : IsBendIn ψ V'.carrier B := ⟨hψ.mem_maximalAtlas, hψ.closedBall_subset, fun x hx =>
      ⟨(h2 x fun h => disjoint_left.1 hK hx (hQ h)).trans (hψ.mem_iff x hx).1,
        (hB x hx).trans (hψ.mem_iff x hx).2⟩, hB'⟩
    obtain ⟨W', hW'⟩ := exists_basedSide_of_isBendIn hBψ hw
    rw [← hW'] at hBψ hB hB'
    obtain ⟨β, hβ⟩ := S.exists_isBend hBψ hw
    refine ⟨W', s' ≪≫ β, hs'.bend hBψ hw hK hβ, fun x hx => (hB' x fun h =>
      disjoint_left.1 hK h hx).trans (h1 x hx), fun x hx => ?_⟩
    by_cases h : x ∈ ψ.source
    · exact hB x h
    · exact (hB' x h).trans ((h2 x hx).trans (hψ.mem_iff_of_notMem x h).symm)

end RefinedNotions.SignedNaturality

end
