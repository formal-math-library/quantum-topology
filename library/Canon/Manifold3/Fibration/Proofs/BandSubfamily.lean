/-
Fewer arcs, with connected complement.
-/
import Canon.Manifold3.Fibration.Proofs.LoopsInUnion
import Mathlib.Analysis.Convex.Contractible

/-!
# Dropping arcs until the complement is connected

Let disjoint open bands be given in a connected space, such that the loops off the centre arcs
are null-homotopic.  An arc whose two sides lie in different components of the complement can be
dropped without losing this property; so some of the arcs have it and a connected complement.

## Main result

* `Manifold3.exists_bandSubfamily_isPathConnected_compl`
-/

open Set Function Topology

namespace Manifold3

variable {X : Type*} [TopologicalSpace X]

/-- The centre of the parameter range across a band. -/
private theorem zero_mem_Icc_neg_one_one : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num

/-- A part of a band given by a convex set of transversal parameters is path connected, and its
loops are null-homotopic. -/
private theorem band_part {k : ℕ} {β : (Fin k × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1 → X}
    (hβ : IsEmbedding β) (i : Fin k) {J : Set ℝ} (hJ : Convex ℝ J) (hJne : J.Nonempty)
    (hJ1 : J ⊆ Icc (-1) 1) :
    IsPathConnected (β '' {q | q.1.1 = i ∧ (q.2 : ℝ) ∈ J}) ∧
      ∀ (x : X) (l : Path x x), (∀ t, l t ∈ β '' {q | q.1.1 = i ∧ (q.2 : ℝ) ∈ J}) →
        l.Homotopic (Path.refl x) := by
  let S : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ J
  have hS : Convex ℝ S := (convex_Icc _ _).prod hJ
  have hSne : S.Nonempty := (nonempty_Icc.2 (by norm_num)).prod hJne
  let ψ : C(↥S, X) := ⟨fun p => β ((i, ⟨p.1.1, p.2.1⟩), ⟨p.1.2, hJ1 p.2.2⟩), by
    have := hβ.continuous
    fun_prop⟩
  have hψ : IsEmbedding ψ := by
    let g : (Fin k × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1 → ℝ × ℝ := fun q => (q.1.2, q.2)
    refine hβ.comp (IsEmbedding.of_comp (g := g) ?_ (by fun_prop) ?_)
    · fun_prop
    · exact IsEmbedding.subtypeVal
  have hran : range ψ = β '' {q | q.1.1 = i ∧ (q.2 : ℝ) ∈ J} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, rfl⟩
      exact ⟨_, ⟨rfl, p.2.2⟩, rfl⟩
    · rintro _ ⟨⟨⟨j, τ⟩, u⟩, ⟨rfl, hu⟩, rfl⟩
      exact ⟨⟨(τ, u), τ.2, hu⟩, rfl⟩
  have : ContractibleSpace S := hS.contractibleSpace hSne
  rw [← hran]
  refine ⟨isPathConnected_range ψ.continuous, fun x l hl => ?_⟩
  let e := hψ.toHomeomorph
  let l' : Path (e.symm ⟨x, by simpa using hl 0⟩) (e.symm ⟨x, by simpa using hl 0⟩) :=
    { toFun := fun t => e.symm ⟨l t, hl t⟩
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hx : x = ψ (e.symm ⟨x, by simpa using hl 0⟩) :=
    (congrArg Subtype.val (e.apply_symm_apply ⟨x, by simpa using hl 0⟩)).symm
  have h := ((SimplyConnectedSpace.paths_homotopic l' (Path.refl _)).map ψ).pathCast hx hx
  have h1 : (l'.map ψ.continuous).cast hx hx = l := by
    ext t
    exact congrArg Subtype.val (e.apply_symm_apply _)
  have h2 : ((Path.refl (e.symm ⟨x, by simpa using hl 0⟩)).map ψ.continuous).cast hx hx =
      Path.refl x := by
    ext t
    exact hx.symm
  rwa [h1, h2] at h

/-- The centre arcs of the bands of a set of indices. -/
private def centreArcs {k : ℕ} (β : (Fin k × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1 → X)
    (S : Finset (Fin k)) : Set X :=
  β '' {q | q.1.1 ∈ S ∧ (q.2 : ℝ) = 0}

/-- **Dropping arcs.**  If the loops off the centre arcs of disjoint open bands in a connected
space are null-homotopic, then the centre arcs of some of the bands have this property and a path
connected complement. -/
theorem exists_bandSubfamily_isPathConnected_compl [T2Space X] [ConnectedSpace X]
    [LocallyPathConnectedSpace X] {k : ℕ} {β : (Fin k × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1 → X}
    (hβ : IsEmbedding β) (ho : IsOpen (β '' {q | |(q.2 : ℝ)| < 1}))
    (hloop : ∀ (x : X) (l : Path x x),
      (∀ t, l t ∉ range fun a => β (a, ⟨0, by norm_num⟩)) → l.Homotopic (Path.refl x)) :
    ∃ (m : ℕ) (e : Fin m → Fin k), Injective e ∧
      IsPathConnected (range fun a : Fin m × Icc (-1 : ℝ) 1 =>
        β ((e a.1, a.2), ⟨0, by norm_num⟩))ᶜ ∧
      ∀ (x : X) (l : Path x x), (∀ t, l t ∉ range fun a : Fin m × Icc (-1 : ℝ) 1 =>
        β ((e a.1, a.2), ⟨0, by norm_num⟩)) → l.Homotopic (Path.refl x) := by
  classical
  let Good : Finset (Fin k) → Prop := fun S =>
    ∀ (x : X) (l : Path x x), (∀ t, l t ∉ centreArcs β S) → l.Homotopic (Path.refl x)
  have hex : ∃ n, ∃ S, S.card = n ∧ Good S := ⟨_, Finset.univ, rfl, fun x l hl => hloop x l
    fun t ⟨a, ha⟩ => hl t ⟨(a, ⟨0, by norm_num⟩), ⟨Finset.mem_univ _, rfl⟩, ha⟩⟩
  obtain ⟨S, hScard, hS⟩ := Nat.find_spec hex
  have hmin : ∀ T, Good T → S.card ≤ T.card := fun T hT =>
    hScard.trans_le (Nat.find_le ⟨T, rfl, hT⟩)
  -- the bands and their sides
  let B : Fin k → Set ℝ → Set X := fun i J => β '' {q | q.1.1 = i ∧ (q.2 : ℝ) ∈ J}
  have hBo : ∀ i (J : Set ℝ), IsOpen J → J ⊆ Ioo (-1) 1 → IsOpen (B i J) := fun i J hJ hJ1 => by
    obtain ⟨O, hO, hOe⟩ := hβ.isInducing.isOpen_iff.1
      ((isOpen_discrete {i}).preimage (continuous_fst.comp continuous_fst) |>.inter
        (hJ.preimage (continuous_subtype_val.comp continuous_snd)))
    convert ho.inter hO using 1
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, abs_lt.2 (hJ1 hq.2), rfl⟩, hOe.symm.subset hq⟩
    · rintro ⟨⟨q, -, rfl⟩, hq⟩
      exact ⟨q, hOe.subset hq, rfl⟩
  set A := centreArcs β S with hA
  have hAc : IsClosed A :=
    ((((isClosed_discrete (S : Set (Fin k))).preimage (continuous_fst.comp continuous_fst)).inter
      (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)).isCompact.image
        hβ.continuous).isClosed
  have hC : IsOpen Aᶜ := hAc.isOpen_compl
  have hmem : ∀ {i J}, i ∈ S → (0 : ℝ) ∉ J → B i J ⊆ Aᶜ := fun {i J} _ h0 => by
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', he⟩
    obtain rfl := hβ.injective he
    exact h0 (hq'.2 ▸ hq.2)
  -- the two sides of every arc are joined off the arcs
  have hjoin : ∀ i ∈ S, ∀ x ∈ B i (Ioo 0 1), ∀ y ∈ B i (Ioo (-1) 0), JoinedIn Aᶜ x y := by
    intro i hi x hx y hy
    by_contra hxy
    obtain ⟨hp, -⟩ := band_part hβ i (convex_Ioo 0 1) (nonempty_Ioo.2 one_pos)
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) le_rfl))
    obtain ⟨hn, -⟩ := band_part hβ i (convex_Ioo (-1) 0) (nonempty_Ioo.2 (by norm_num))
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl zero_le_one))
    obtain ⟨hb, hbl⟩ := band_part hβ i (convex_Ioo (-1) 1) (nonempty_Ioo.2 (by norm_num))
      Ioo_subset_Icc_self
    have hxA : x ∈ Aᶜ := hmem hi (fun h => lt_irrefl _ h.1) hx
    have hyA : y ∈ Aᶜ := hmem hi (fun h => lt_irrefl _ h.2) hy
    set P := pathComponentIn Aᶜ x
    set N := pathComponentIn Aᶜ y
    have hP : B i (Ioo 0 1) ⊆ P := fun z hz =>
      (hp.joinedIn x hx z hz).mono (hmem hi fun h => lt_irrefl _ h.1)
    have hN : B i (Ioo (-1) 0) ⊆ N := fun z hz =>
      (hn.joinedIn y hy z hz).mono (hmem hi fun h => lt_irrefl _ h.2)
    have hPN : ∀ z, z ∈ P → z ∉ N := fun z hz hz' => hxy (hz.trans hz'.symm)
    have hPA : P ⊆ Aᶜ := pathComponentIn_subset
    have hNA : N ⊆ Aᶜ := pathComponentIn_subset
    have hPl : ∀ (z : X) (l : Path z z), (∀ t, l t ∈ P) → l.Homotopic (Path.refl z) :=
      fun z l hl => hS z l fun t => hPA (hl t)
    have hNl : ∀ (z : X) (l : Path z z), (∀ t, l t ∈ N) → l.Homotopic (Path.refl z) :=
      fun z l hl => hS z l fun t => hNA (hl t)
    have hPb : P ∩ B i (Ioo (-1) 1) = B i (Ioo 0 1) := by
      refine Subset.antisymm ?_ (subset_inter hP (image_mono fun q hq =>
        ⟨hq.1, Ioo_subset_Ioo_left (by norm_num) hq.2⟩))
      rintro _ ⟨hzP, q, hq, rfl⟩
      rcases lt_trichotomy (q.2 : ℝ) 0 with h | h | h
      · exact absurd (hN ⟨q, ⟨hq.1, hq.2.1, h⟩, rfl⟩) (hPN _ hzP)
      · exact absurd ⟨q, ⟨hq.1.symm ▸ hi, h⟩, rfl⟩ (hPA hzP)
      · exact ⟨q, ⟨hq.1, h, hq.2.2⟩, rfl⟩
    set U := P ∪ B i (Ioo (-1) 1)
    have hUo : IsOpen U := (hC.pathComponentIn x).union (hBo i _ isOpen_Ioo Subset.rfl)
    have hUp : IsPathConnected U := (isPathConnected_pathComponentIn hxA).union hb
      (hp.nonempty.mono (hPb.symm.subset))
    have hUl : ∀ (z : X) (l : Path z z), (∀ t, l t ∈ U) → l.Homotopic (Path.refl z) :=
      fun z l hl => Path.homotopic_refl_of_forall_mem_union (hC.pathComponentIn x)
        (hBo i _ isOpen_Ioo Subset.rfl) (isPathConnected_pathComponentIn hxA) hb
        (hPb ▸ hp) hPl hbl l hl
    have hUN : U ∩ N = B i (Ioo (-1) 0) := by
      refine Subset.antisymm ?_ (subset_inter (fun z hz => .inr (by
        obtain ⟨q, hq, rfl⟩ := hz
        exact ⟨q, ⟨hq.1, Ioo_subset_Ioo_right zero_le_one hq.2⟩, rfl⟩)) hN)
      rintro _ ⟨hzP | ⟨q, hq, rfl⟩, hzN⟩
      · exact absurd hzN (hPN _ hzP)
      rcases lt_trichotomy (q.2 : ℝ) 0 with h | h | h
      · exact ⟨q, ⟨hq.1, hq.2.1, h⟩, rfl⟩
      · exact absurd ⟨q, ⟨hq.1.symm ▸ hi, h⟩, rfl⟩ (hNA hzN)
      · exact absurd hzN (hPN _ (hP ⟨q, ⟨hq.1, h, hq.2.2⟩, rfl⟩))
    have hUNl : ∀ (z : X) (l : Path z z), (∀ t, l t ∈ U ∪ N) → l.Homotopic (Path.refl z) :=
      fun z l hl => Path.homotopic_refl_of_forall_mem_union hUo (hC.pathComponentIn y) hUp
        (isPathConnected_pathComponentIn hyA) (hUN ▸ hn) hUl hNl l hl
    -- so the arc can be dropped
    refine absurd (hmin (S.erase i) fun z l hl => ?_)
      (not_le.2 (Finset.card_erase_lt_of_mem hi))
    by_cases hmeet : ∃ t, l t ∈ A
    swap
    · exact hS z l fun t h => hmeet ⟨t, h⟩
    obtain ⟨t₀, q, hq, hqt⟩ := hmeet
    have hqi : q.1.1 = i := by
      by_contra h
      exact hl t₀ ⟨q, ⟨Finset.mem_erase.2 ⟨h, hq.1⟩, hq.2⟩, hqt⟩
    refine hUNl z l fun t => ?_
    set R := Aᶜ \ (U ∪ N)
    have hR : IsOpen R := by
      refine isOpen_iff_forall_mem_open.2 fun w hw => ⟨pathComponentIn Aᶜ w, fun v hv => ?_,
        hC.pathComponentIn w, mem_pathComponentIn_self hw.1⟩
      have hvA : v ∈ Aᶜ := pathComponentIn_subset hv
      refine ⟨hvA, fun h => hw.2 ?_⟩
      rcases h with (h | ⟨p, hp', rfl⟩) | h
      · exact .inl (.inl (h.trans hv.symm))
      · rcases lt_trichotomy (p.2 : ℝ) 0 with h0 | h0 | h0
        · exact .inr ((hN ⟨p, ⟨hp'.1, hp'.2.1, h0⟩, rfl⟩).trans hv.symm)
        · exact absurd ⟨p, ⟨hp'.1.symm ▸ hi, h0⟩, rfl⟩ hvA
        · exact .inl (.inl ((hP ⟨p, ⟨hp'.1, h0, hp'.2.2⟩, rfl⟩).trans hv.symm))
      · exact .inr (h.trans hv.symm)
    have hcov : range l ⊆ (U ∪ N) ∪ R := by
      rintro _ ⟨u, rfl⟩
      by_cases h : l u ∈ U ∪ N
      · exact .inl h
      refine .inr ⟨fun ⟨p, hp', he⟩ => ?_, h⟩
      by_cases hpi : p.1.1 = i
      · exact h (.inl (.inr (he ▸ ⟨p, ⟨hpi, by rw [hp'.2]; norm_num⟩, rfl⟩)))
      · exact hl u ⟨p, ⟨Finset.mem_erase.2 ⟨hpi, hp'.1⟩, hp'.2⟩, he⟩
    refine (isPreconnected_range l.continuous).subset_left_of_subset_union
      (hUo.union (hC.pathComponentIn y)) hR disjoint_sdiff_right hcov
      ⟨l t₀, mem_range_self t₀, .inl (.inr (hqt ▸ ⟨q, ⟨hqi, by rw [hq.2]; norm_num⟩, rfl⟩))⟩
      (mem_range_self t)
  -- the complement is connected
  have hAne : Aᶜ.Nonempty := by
    by_cases h : ∃ i, i ∈ S
    · obtain ⟨i, hi⟩ := h
      exact ⟨_, hmem (J := Ioo 0 1) hi (fun h => lt_irrefl _ h.1)
        ⟨((i, ⟨0, by norm_num⟩), ⟨1 / 2, by norm_num⟩), ⟨rfl, by norm_num⟩, rfl⟩⟩
    · obtain ⟨x⟩ : Nonempty X := inferInstance
      exact ⟨x, fun ⟨q, hq, _⟩ => h ⟨_, hq.1⟩⟩
  obtain ⟨x₀, hx₀⟩ := hAne
  have hpc : IsPathConnected Aᶜ := by
    set K := pathComponentIn Aᶜ x₀
    suffices hK : Aᶜ ⊆ K from
      ⟨x₀, hx₀, fun {y} hy => hK hy⟩
    let W : Set X := K ∪ ⋃ i ∈ S, ⋃ (_ : (B i (Ioo 0 1) ∩ K).Nonempty), B i (Ioo (-1) 1)
    let W' : Set X := (Aᶜ \ K) ∪
      ⋃ i ∈ S, ⋃ (_ : ¬(B i (Ioo 0 1) ∩ K).Nonempty), B i (Ioo (-1) 1)
    have hside : ∀ i ∈ S, ∀ q, q.1.1 = i → (q.2 : ℝ) ∈ Ioo (-1) 1 → (q.2 : ℝ) ≠ 0 →
        ∀ w ∈ B i (Ioo 0 1), JoinedIn Aᶜ w (β q) := by
      intro i hi q hqi hq hq0 w hw
      rcases lt_or_gt_of_ne hq0 with h | h
      · exact hjoin i hi w hw _ ⟨q, ⟨hqi, hq.1, h⟩, rfl⟩
      · obtain ⟨hp, -⟩ := band_part hβ i (convex_Ioo 0 1) (nonempty_Ioo.2 one_pos)
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) le_rfl))
        exact (hp.joinedIn w hw _ ⟨q, ⟨hqi, h, hq.2⟩, rfl⟩).mono
          (hmem hi fun h => lt_irrefl _ h.1)
    have hWo : IsOpen W := (hC.pathComponentIn x₀).union (isOpen_iUnion fun i =>
      isOpen_iUnion fun _ => isOpen_iUnion fun _ => hBo i _ isOpen_Ioo Subset.rfl)
    have hW'o : IsOpen W' := by
      refine IsOpen.union (isOpen_iff_forall_mem_open.2 fun w hw => ⟨pathComponentIn Aᶜ w,
        fun v hv => ⟨pathComponentIn_subset hv, fun h => hw.2 (h.trans hv.symm)⟩,
        hC.pathComponentIn w, mem_pathComponentIn_self hw.1⟩) (isOpen_iUnion fun i =>
        isOpen_iUnion fun _ => isOpen_iUnion fun _ => hBo i _ isOpen_Ioo Subset.rfl)
    have hcov : (univ : Set X) ⊆ W ∪ W' := fun v _ => by
      by_cases hv : v ∈ Aᶜ
      · by_cases h : v ∈ K
        exacts [.inl (.inl h), .inr (.inl ⟨hv, h⟩)]
      obtain ⟨q, hq, rfl⟩ := not_not.1 hv
      have hqB : β q ∈ B q.1.1 (Ioo (-1) 1) := ⟨q, ⟨rfl, by rw [hq.2]; norm_num⟩, rfl⟩
      by_cases h : (B q.1.1 (Ioo 0 1) ∩ K).Nonempty
      · exact .inl (.inr (mem_iUnion₂.2 ⟨_, hq.1, mem_iUnion.2 ⟨h, hqB⟩⟩))
      · exact .inr (.inr (mem_iUnion₂.2 ⟨_, hq.1, mem_iUnion.2 ⟨h, hqB⟩⟩))
    have hdisj : Disjoint W W' := by
      refine disjoint_left.2 ?_
      rintro v hv hv'
      -- in either set a point off the arcs decides the component
      have hKW : ∀ q, q.1.1 ∈ S → (q.2 : ℝ) ∈ Ioo (-1) 1 → (q.2 : ℝ) ≠ 0 →
          (β q ∈ K ↔ (B q.1.1 (Ioo 0 1) ∩ K).Nonempty) := by
        intro q hqS hq hq0
        constructor
        · intro h
          have hw : β ((q.1.1, ⟨0, by norm_num⟩), ⟨1 / 2, by norm_num⟩) ∈ B q.1.1 (Ioo 0 1) :=
            ⟨((q.1.1, ⟨0, by norm_num⟩), ⟨1 / 2, by norm_num⟩), ⟨rfl, by norm_num⟩, rfl⟩
          exact ⟨_, hw, h.trans (hside _ hqS q rfl hq hq0 _ hw).symm⟩
        · rintro ⟨w, hw, hwK⟩
          exact hwK.trans (hside _ hqS q rfl hq hq0 w hw)
      rcases hv with hv | hv <;> rcases hv' with hv' | hv'
      · exact hv'.2 hv
      · simp only [mem_iUnion] at hv'
        obtain ⟨i, hi, hne, q, ⟨hqi, hq⟩, rfl⟩ := hv'
        subst hqi
        refine hne ((hKW q hi hq fun h0 => ?_).1 hv)
        exact pathComponentIn_subset hv ⟨q, ⟨hi, h0⟩, rfl⟩
      · simp only [mem_iUnion] at hv
        obtain ⟨i, hi, hne, q, ⟨hqi, hq⟩, rfl⟩ := hv
        subst hqi
        exact hv'.2 ((hKW q hi hq fun h0 => hv'.1 ⟨q, ⟨hi, h0⟩, rfl⟩).2 hne)
      · simp only [mem_iUnion] at hv hv'
        obtain ⟨i, -, hne, q, ⟨hqi, -⟩, rfl⟩ := hv
        obtain ⟨j, -, hne', q', ⟨hqj, -⟩, he⟩ := hv'
        obtain rfl := hβ.injective he
        exact hne' (hqj.symm.trans hqi ▸ hne)
    intro v hv
    rcases isPreconnected_univ.subset_or_subset hWo hW'o hdisj hcov with h | h
    · rcases h (mem_univ v) with hvK | hvB
      · exact hvK
      simp only [mem_iUnion] at hvB
      obtain ⟨i, hi, ⟨w, hw, hwK⟩, q, ⟨hqi, hq⟩, rfl⟩ := hvB
      exact hwK.trans (hside i hi q hqi hq (fun h0 => hv ⟨q, ⟨hqi.symm ▸ hi, h0⟩, rfl⟩) w hw)
    · exact absurd (h (mem_univ x₀)) (disjoint_left.1 hdisj (.inl (mem_pathComponentIn_self hx₀)))
  let e : Fin S.card → Fin k := fun j => S.orderEmbOfFin rfl j
  have hrange : (range fun a : Fin S.card × Icc (-1 : ℝ) 1 =>
      β ((e a.1, a.2), ⟨0, by norm_num⟩)) = A := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨a, rfl⟩
      exact ⟨_, ⟨S.orderEmbOfFin_mem rfl a.1, rfl⟩, rfl⟩
    · rintro _ ⟨⟨⟨i, τ⟩, u⟩, ⟨hi, hu⟩, rfl⟩
      obtain ⟨j, hj⟩ : i ∈ range e := by
        rw [show range e = (S : Set (Fin k)) from S.range_orderEmbOfFin rfl]
        exact hi
      exact ⟨(j, τ), congrArg β (Prod.ext (Prod.ext hj rfl) (Subtype.ext hu.symm))⟩
  refine ⟨S.card, e, (S.orderEmbOfFin rfl).injective, hrange ▸ hpc, fun x l hl => ?_⟩
  exact hS x l fun t h => hl t (hrange.symm.subset h)

end Manifold3
