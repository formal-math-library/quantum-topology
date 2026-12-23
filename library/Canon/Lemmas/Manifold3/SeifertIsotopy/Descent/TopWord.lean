/-
The free group of the top side of a frame, read on lines by their steps.
-/
import Canon.Lemmas.FundamentalGroup.CocycleHom
import Canon.Lemmas.FundamentalGroup.CutCocycle
import Canon.Lemmas.FundamentalGroup.VanKampenCollar
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.LineSteps
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Pieces

/-!
# The group of the top side

The windings in the two parts of the top side give a homomorphism of the group of the level onto
the free group of rank two. It is trivial on loops in a simply connected subset of the top side,
on a line cut at the sides of the strips it is the inverse of the word of the steps, and on a
curve cut into pieces of the parts that of the word of their windings.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.exists_topHom`
-/

open Set Function Topology
open FreeGroup (of)
open scoped unitInterval Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The segment across a strip between two heights that are not integral misses the spots. -/
theorem segment_mem_spotStrip_diff {k : ℤ} {a b : ℂ} (ha : a.re = k / 2) (hb : b.re = (k + 1) / 2)
    (ha' : ∀ n : ℤ, a.im ≠ n) (hb' : ∀ n : ℤ, b.im ≠ n) (t : I) :
    Path.segment a b t ∈ spotStrip k \ spots := by
  have hre : (Path.segment a b t).re = ((k : ℝ) + t) / 2 := by
    simp [AffineMap.lineMap_apply_module, ha, hb]
    ring
  have h0 := t.2.1
  have h1 := t.2.2
  refine ⟨⟨by rw [hre]; linarith, by rw [hre]; linarith⟩, ?_⟩
  rintro ⟨m, n, hm, hn⟩
  rw [hre] at hm
  have e1 : (k : ℝ) ≤ (m : ℤ) := by linarith
  have e2 : (m : ℝ) ≤ (k + 1 : ℤ) := by push_cast; linarith
  norm_cast at e1
  have e3 : m ≤ k + 1 := by exact_mod_cast e2
  rcases (show m = k ∨ m = k + 1 by omega) with rfl | rfl
  · have ht : t = 0 := Subtype.ext (show (t : ℝ) = 0 by linarith)
    rw [ht, Path.source] at hn
    exact ha' n hn
  · push_cast at hm
    have ht : t = 1 := Subtype.ext (show (t : ℝ) = 1 by linarith)
    rw [ht, Path.target] at hn
    exact hb' n hn

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  (F : LevelFrame L A A' D D' α β)

/-- **The group of the top side.** -/
theorem exists_topHom (hcop : ∀ i : Fin 3, i ≠ 0 → IsCoprime (α i) (β i))
    (hL : IsPathConnected L) (hD' : IsPathConnected (D' ∩ L)) {i : Fin 3} (hi : i ≠ 0)
    (W : Fin 3 → M → Circle) (hW : ∀ l, l ≠ 0 → F.IsPartTurn l (W l)) (x : L) :
    ∃ ρ : FundamentalGroup L x →* FreeGroup (Fin 2), Surjective ρ ∧
      (∀ S : Set M, S ⊆ A' → SimplyConnectedSpace S → ∀ (y : L) (w : Path x y) (q : Path y y),
        (∀ t, (q t : M) ∈ S) → ρ (FundamentalGroup.fromPath ⟦(w.trans q).trans w.symm⟧) = 1) ∧
      (∀ e : ℝ → L, Continuous e → ∀ q : Path x x, ∀ (n : ℕ) (ν : ℕ → ℝ) (τ : ℕ → Fin 3)
        (w : ℕ → ℤ), (∀ t : I, q t = e (AffineMap.lineMap (ν 0) (ν n) (t : ℝ))) →
        (∀ p < n, τ p ≠ 0 ∧ F.IsPiece (Subtype.val ∘ e) (τ p) (ν p) (ν (p + 1)) ∧
          HasWinding (W (τ p)) (Subtype.val ∘ e) (ν p) (ν (p + 1)) (w p)) →
        ρ (FundamentalGroup.fromPath ⟦q⟧) = (((List.range n).map fun p =>
          of (if τ p = i then 0 else 1 : Fin 2) ^ w p).prod)⁻¹) ∧
      ∀ c : ℝ → ℂ, Continuous c → (∀ t, c t ∉ spots) → ∀ q : Path x x,
        (∀ t : I, (q t : M) = F.chart (c t)) → ∀ (n : ℕ) (ν : ℕ → ℝ) (κ m f : ℕ → ℤ),
        ν 0 = 0 → ν n = 1 → (∀ p < n, ν p ≤ ν (p + 1)) →
        (∀ p ≤ n, (c (ν p)).re = m p / 2 ∧ ⌊(c (ν p)).im⌋ = f p) →
        (∀ p < n, (m p = κ p ∨ m p = κ p + 1) ∧ (m (p + 1) = κ p ∨ m (p + 1) = κ p + 1) ∧
          MapsTo c (Icc (ν p) (ν (p + 1))) (spotStrip (κ p))) →
        ρ (FundamentalGroup.fromPath ⟦q⟧) = (((List.range n).map fun p =>
          stepLetter α β i (κ p) (m (p + 1) - m p) (f (p + 1) - f p)).prod)⁻¹ := by
  let g : Fin 3 → FreeGroup (Fin 2) := fun l => of (if l = i then 0 else 1)
  obtain ⟨Φ, hΦ, hval⟩ := VanKampen.exists_isCocycleOn_pieces
    (P := (Subtype.val : A' → M) ⁻¹' F.part 1) (Q := Subtype.val ⁻¹' F.part 2)
    (W := W 1 ∘ Subtype.val) (W' := W 2 ∘ Subtype.val)
    ((F.isClosed_part 1 (by decide)).preimage continuous_subtype_val)
    ((F.isClosed_part 2 (by decide)).preimage continuous_subtype_val)
    (eq_univ_of_forall fun x => F.union_part.ge x.2)
    ((hW 1 (by decide)).1.comp continuous_subtype_val.continuousOn fun x hx => hx)
    ((hW 2 (by decide)).1.comp continuous_subtype_val.continuousOn fun x hx => hx)
    (fun x hx => (hW 1 (by decide)).2.1 _ ⟨hx.1, (F.inter_part.le hx).2⟩)
    (fun x hx => (hW 2 (by decide)).2.1 _ ⟨hx.2, (F.inter_part.le hx).2⟩) (g 1) (g 2)
  -- the value in a part
  have hpart : ∀ {l : Fin 3} (hl : l ≠ 0) {a b : A'} (p : Path a b) (θ : I → ℝ) (n : ℤ),
      Continuous θ → (a : M) ∈ D' → (b : M) ∈ D' → θ 1 - θ 0 = n →
      (∀ r, (p r : M) ∈ F.part l) → (∀ r, W l (p r) = Circle.exp (2 * π * θ r)) →
      Φ _ _ p = g l ^ n := by
    intro l hl a b p θ n hθ ha hb hn hmem hexp
    have hab : ∀ {y : A'}, (y : M) ∈ D' → y ∈ (Subtype.val : A' → M) ⁻¹' F.part 1 ∩
        Subtype.val ⁻¹' F.part 2 := fun {y} hy =>
      ⟨F.mem_part_of_mem (by decide) y.2 hy, F.mem_part_of_mem (by decide) y.2 hy⟩
    obtain ⟨h1, h2⟩ := hval p θ n hθ (hab ha) (hab hb) hn
    fin_cases l
    · exact absurd rfl hl
    · exact h1 hmem hexp
    · exact h2 hmem hexp
  let ι : C(L, A') := ⟨fun y => ⟨y, (F.level_subset y.2).2⟩, by fun_prop⟩
  let ι' : C(L, (univ : Set A')) := ⟨fun y => ⟨ι y, mem_univ _⟩, ι.continuous.subtype_mk _⟩
  obtain ⟨ρ, hρ⟩ := VanKampen.exists_monoidHom_of_mul (X := L)
    (fun a b p => Φ _ _ (p.map ι.continuous))
    (fun p q => hΦ.map_trans ι (fun _ => mem_univ _) p q)
    (fun p q h => hΦ.2 _ _ (fun _ => mem_univ _) (fun _ => mem_univ _)
      (Path.Homotopic.of_forall_eq (p' := p.map ι'.continuous) (q' := q.map ι'.continuous)
        (fun _ => rfl) (fun _ => rfl) (h.map ι'))) x
  have hloop : ∀ {y : L} (w : Path x y) (q : Path y y),
      ρ (FundamentalGroup.fromPath ⟦(w.trans q).trans w.symm⟧) = Φ _ _ (w.map ι.continuous) *
        (Φ _ _ (q.map ι.continuous))⁻¹ * (Φ _ _ (w.map ι.continuous))⁻¹ := fun {y} w q => by
    rw [show ρ (FundamentalGroup.fromPath ⟦(w.trans q).trans w.symm⟧) = _ from hρ _]
    simp only [hΦ.map_trans ι fun _ => mem_univ _]
    rw [show w.symm.map ι.continuous = (w.map ι.continuous).symm from (Path.map_symm w ι.continuous).symm,
      hΦ.symm _ fun _ => mem_univ _]
    group
  -- a path in the dividing circle
  have hflat : ∀ {a b : L} (p : Path a b), (∀ r, (p r : M) ∈ D') →
      Φ _ _ (p.map ι.continuous) = 1 := fun {a b} p hp => by
    rw [hpart (l := 1) (by decide) (p.map ι.continuous) (fun _ => 0) 0 continuous_const
      (show (a : M) ∈ D' by simpa using hp 0) (show (b : M) ∈ D' by simpa using hp 1) (by simp)
      (fun r => F.mem_part_of_mem (by decide) (ι (p r)).2 (hp r))
      (fun r => ((hW 1 (by decide)).2.1 _ ⟨F.mem_part_of_mem (by decide) (ι (p r)).2 (hp r), hp r⟩).trans
        (by simp)), zpow_zero]
  -- a segment of a line in a strip
  have hstep : ∀ (c : ℝ → ℂ) (k : ℤ), (∀ t, c t ∉ spots) → ∀ {a b : A'} (p : Path a b)
      (s : I → ℝ), Continuous s → (∀ r, c (s r) ∈ spotStrip k) → Continuous c →
      (∀ r, (p r : M) = F.chart (c (s r))) → ∀ {m m' f f' : ℤ}, (m = k ∨ m = k + 1) →
      (m' = k ∨ m' = k + 1) → (c (s 0)).re = m / 2 → (c (s 1)).re = m' / 2 →
      ⌊(c (s 0)).im⌋ = f → ⌊(c (s 1)).im⌋ = f' →
      Φ _ _ p = stepLetter α β i k (m' - m) (f' - f) := by
    intro c k hoff a b p s hs hin hc hp m m' f f' hm hm' hre hre' him him'
    have hl : stripPart k ≠ 0 := by unfold stripPart; split_ifs <;> decide
    obtain ⟨ℓ, hℓ, hexp, hends⟩ := (hW _ hl).2.2 k rfl
    have hend : ∀ {z : ℂ} {m f : ℤ}, z ∉ spots → (m = k ∨ m = k + 1) → z.re = m / 2 →
        ⌊z.im⌋ = f → ℓ z = (α (stripPart k) * (m - k) + β (stripPart k) * f : ℤ) := by
      intro z m f hz hm hre him
      subst him
      rcases hm with rfl | rfl
      · rw [(hends z hz).1 hre]; simp
      · rw [(hends z hz).2 (by rw [hre]; push_cast; ring)]; simp
    refine hpart hl p (fun r => ℓ (c (s r))) _
      (hℓ.comp_continuous (hc.comp hs) fun r => ⟨hin r, hoff _⟩) ?_ ?_ ?_ ?_ ?_
    · rw [← p.source, hp]
      exact (F.chart_mem_dividing _ (hoff _)).2 ⟨m, hre⟩
    · rw [← p.target, hp]
      exact (F.chart_mem_dividing _ (hoff _)).2 ⟨m', hre'⟩
    · rw [hend (hoff _) hm hre him, hend (hoff _) hm' hre' him', stepWinding]
      push_cast
      ring
    · intro r
      rw [hp]
      exact F.image_strip k (mem_image_of_mem _ ⟨hin r, hoff _⟩)
    · intro r
      rw [hp]
      exact hexp _ ⟨hin r, hoff _⟩
  refine ⟨ρ, ?_, fun S hS _ y w q hq => ?_, fun e he q n ν τ w hq hpiece => ?_,
    fun c hc hoff q hq n ν κ m f h0 h1 hν hend hin => ?_⟩
  · -- across a strip and back along the circle
    have hmem : ∀ {k : ℤ} {z : ℂ}, z.re = k / 2 → z ∉ spots → F.chart z ∈ D' ∩ L :=
      fun {k z} h hz => ⟨(F.chart_mem_dividing z hz).2 ⟨k, h⟩, (F.chart_mem hz).1⟩
    have h00 : (⟨0, 1 / 2⟩ : ℂ) ∉ spots := by
      rintro ⟨m, n, -, h⟩
      simp at h
      have : (2 * n : ℤ) = 1 := by exact_mod_cast (show ((2 * n : ℤ) : ℝ) = 1 by push_cast; linarith)
      omega
    let z : L := ⟨F.chart ⟨0, 1 / 2⟩, (F.chart_mem h00).1⟩
    obtain ⟨P⟩ : Joined x z := (hL.joinedIn x x.2 z z.2).joined_subtype
    set d := Φ _ _ (P.map ι.continuous)
    set H := ρ.range.map (MulAut.conj d⁻¹).toMonoidHom with hH
    have hgen : ∀ (k e : ℤ), g (stripPart k) ^ (α (stripPart k) + β (stripPart k) * e) ∈ H := by
      intro k e
      set a : ℂ := ⟨(k : ℝ) / 2, 1 / 2⟩ with ha
      set b : ℂ := ⟨((k : ℝ) + 1) / 2, e + 1 / 2⟩ with hb
      have half : ∀ (j n : ℤ), (j : ℝ) + 1 / 2 ≠ n := fun j n h => by
        have : (2 * (n - j) : ℤ) = 1 := by
          exact_mod_cast (show ((2 * (n - j) : ℤ) : ℝ) = 1 by push_cast; linarith)
        omega
      have hseg := segment_mem_spotStrip_diff (k := k) (a := a) (b := b) rfl rfl
        (fun n => by simpa [ha] using half 0 n) fun n => half e n
      have hc : Continuous fun r => F.chart (Path.segment a b r) :=
        continuous_iff_continuousAt.2 fun r => (F.continuousAt_chart (hseg r).2).comp
          (Path.segment a b).continuous.continuousAt
      let s : Path (⟨F.chart a, (F.chart_mem (by simpa using (hseg 0).2)).1⟩ : L)
          ⟨F.chart b, (F.chart_mem (by simpa using (hseg 1).2)).1⟩ :=
        { toFun := fun r => ⟨F.chart (Path.segment a b r), (F.chart_mem (hseg r).2).1⟩
          continuous_toFun := hc.subtype_mk _
          source' := Subtype.ext (by simp)
          target' := Subtype.ext (by simp) }
      have haD := hmem (k := k) (z := a) rfl (by simpa using (hseg 0).2)
      have hbD := hmem (k := k + 1) (z := b) (by simp [hb]) (by simpa using (hseg 1).2)
      have hz : (z : M) ∈ D' ∩ L := hmem (k := 0) (by simp) h00
      obtain ⟨w₁, hw₁⟩ := hD'.joinedIn _ hz _ haD
      obtain ⟨w₂, hw₂⟩ := hD'.joinedIn _ hbD _ haD
      let w₁' : Path z ⟨F.chart a, haD.2⟩ :=
        { toFun := fun r => ⟨w₁ r, (hw₁ r).2⟩
          continuous_toFun := w₁.continuous.subtype_mk _
          source' := Subtype.ext w₁.source
          target' := Subtype.ext w₁.target }
      let w₂' : Path (⟨F.chart b, hbD.2⟩ : L) ⟨F.chart a, haD.2⟩ :=
        { toFun := fun r => ⟨w₂ r, (hw₂ r).2⟩
          continuous_toFun := w₂.continuous.subtype_mk _
          source' := Subtype.ext w₂.source
          target' := Subtype.ext w₂.target }
      have hs : Φ _ _ (s.map ι.continuous) =
          g (stripPart k) ^ (α (stripPart k) + β (stripPart k) * e) := by
        -- the segment as a line off the spots
        let c : ℝ → ℂ := fun t => Path.segment a b (projIcc 0 1 zero_le_one t)
        have hcs : ∀ r : I, c r = Path.segment a b r := fun r => by simp [c]
        rw [hstep c k (fun t => (hseg _).2) (s.map ι.continuous) (fun r => (r : ℝ))
          continuous_subtype_val (fun r => (hseg _).1) ((Path.segment a b).continuous.comp
            continuous_projIcc) (fun r => by rw [hcs]; rfl) (m := k) (m' := k + 1) (f := 0)
          (f' := e) (Or.inl rfl) (Or.inr rfl) (by rw [hcs, Path.source])
          (by rw [hcs, Path.target]; simp [hb]) (by rw [hcs, Path.source]; norm_num [ha])
          (by rw [hcs, Path.target]; norm_num [hb, Int.floor_add_intCast])]
        simp [stepLetter, stepWinding, g]
      refine Subgroup.mem_map.2 ⟨(ρ (FundamentalGroup.fromPath
        ⟦((P.trans w₁').trans (s.trans w₂')).trans (P.trans w₁').symm⟧))⁻¹,
        inv_mem ⟨_, rfl⟩, ?_⟩
      simp only [hloop, hΦ.map_trans ι fun _ => mem_univ _, hflat w₁' fun r => (hw₁ r).1,
        hflat w₂' fun r => (hw₂ r).1, hs, mul_one, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        inv_inv, mul_inv_rev, ← mul_assoc, inv_mul_cancel, one_mul, d]
      group
    have hg : ∀ l : Fin 3, l ≠ 0 → g l ∈ H := by
      intro l hl
      obtain ⟨k, rfl⟩ : ∃ k, stripPart k = l := by
        fin_cases l
        exacts [absurd rfl hl, ⟨0, by simp [stripPart]⟩, ⟨1, by simp [stripPart]⟩]
      obtain ⟨u, v, huv⟩ := hcop _ hl
      have hb : g (stripPart k) ^ β (stripPart k) ∈ H := by
        have := mul_mem (hgen k 1) (inv_mem (hgen k 0))
        rwa [← zpow_neg, ← zpow_add, show α (stripPart k) + β (stripPart k) * 1 +
          -(α (stripPart k) + β (stripPart k) * 0) = β (stripPart k) by ring] at this
      have ha := hgen k 0
      rw [mul_zero, add_zero] at ha
      have := mul_mem (zpow_mem ha u) (zpow_mem hb v)
      rwa [← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm _ u, mul_comm _ v, huv, zpow_one] at this
    have htop : H = ⊤ := by
      rw [eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · simpa [g] using hg i hi
      · obtain ⟨l, hl, hli⟩ : ∃ l : Fin 3, l ≠ 0 ∧ l ≠ i := by
          fin_cases i
          exacts [absurd rfl hi, ⟨2, by decide, by decide⟩, ⟨1, by decide, by decide⟩]
        simpa [g, hli] using hg l hl
    intro y
    obtain ⟨y', ⟨u, rfl⟩, hy⟩ := htop.ge (Subgroup.mem_top (MulAut.conj d⁻¹ y))
    exact ⟨u, (MulAut.conj d⁻¹).injective hy⟩
  · rw [hloop]
    have hy : (y : M) ∈ S := by simpa using hq 0
    let qS : Path (⟨y, hy⟩ : S) ⟨y, hy⟩ :=
      { toFun := fun t => ⟨q t, hq t⟩
        continuous_toFun := (continuous_subtype_val.comp q.continuous).subtype_mk _
        source' := Subtype.ext (by simp)
        target' := Subtype.ext (by simp) }
    let k : C(S, A') := ⟨fun z => ⟨z, hS z.2⟩, by fun_prop⟩
    rw [VanKampen.congr_of_forall_eq Φ (q.map ι.continuous) (qS.map k.continuous)
        fun t => rfl,
      hΦ.map_eq k (fun _ => mem_univ _) qS (Path.refl _),
      hΦ.of_forall_eq_const (mem_univ (k ⟨y, hy⟩)) ((Path.refl (⟨y, hy⟩ : S)).map k.continuous)
        fun t => rfl]
    group
  · let eA : C(ℝ, A') := ι.comp ⟨e, he⟩
    rw [show ρ (FundamentalGroup.fromPath ⟦q⟧) = _ from hρ q]
    refine congrArg _ ?_
    show Φ _ _ (q.map ι.continuous) = _
    rw [VanKampen.congr_of_forall_eq Φ _ ((Path.segment (ν 0) (ν n)).map eA.continuous) fun t =>
      congrArg ι (hq t), ← hΦ.prod_segments eA ν n]
    refine congrArg List.prod (List.map_congr_left fun p hp => ?_)
    obtain ⟨hτ, hpc, θ, hθ, hθW, hθn⟩ := hpiece p (List.mem_range.1 hp)
    have hline : ∀ r : I, Path.segment (ν p) (ν (p + 1)) r ∈ Icc (ν p) (ν (p + 1)) := fun r => by
      rw [← segment_eq_Icc hpc.lt.le (𝕜 := ℝ), ← Path.range_segment]
      exact mem_range_self r
    exact hpart hτ _ (fun r => θ (Path.segment (ν p) (ν (p + 1)) r)) (w p)
      (hθ.comp_continuous (Path.segment _ _).continuous hline) hpc.start_mem hpc.end_mem
      (by simpa using hθn) (fun r => (hpc.mapsTo (hline r)).1) fun r => hθW _ (hline r)
  · let e : C(ℝ, A') := ⟨fun t => ι ⟨F.chart (c t), (F.chart_mem (hoff t)).1⟩,
      ι.continuous.comp (Continuous.subtype_mk (continuous_iff_continuousAt.2 fun t =>
        (F.continuousAt_chart (hoff t)).comp hc.continuousAt) _)⟩
    rw [show ρ (FundamentalGroup.fromPath ⟦q⟧) = _ from hρ q]
    refine congrArg _ ?_
    show Φ _ _ (q.map ι.continuous) = _
    rw [VanKampen.congr_of_forall_eq Φ _ ((Path.segment (ν 0) (ν n)).map e.continuous) fun t =>
      Subtype.ext (by simp [e, ι, hq, h0, h1, AffineMap.lineMap_apply_module]),
      ← hΦ.prod_segments e ν n]
    refine congrArg List.prod (List.map_congr_left fun p hp => ?_)
    have hp' := List.mem_range.1 hp
    obtain ⟨hm, hm', hmaps⟩ := hin p hp'
    refine hstep c (κ p) hoff _ (fun r => Path.segment (ν p) (ν (p + 1)) r)
      (Path.segment _ _).continuous (fun r => hmaps ?_) hc (fun r => rfl) hm hm' ?_ ?_ ?_ ?_
    · rw [← segment_eq_Icc (hν p hp') (𝕜 := ℝ), ← Path.range_segment]
      exact mem_range_self r
    · simpa using (hend p hp'.le).1
    · simpa using (hend (p + 1) hp').1
    · simpa using (hend p hp'.le).2
    · simpa using (hend (p + 1) hp').2

end LevelFrame

end Manifold3.SeifertIsotopy

end
