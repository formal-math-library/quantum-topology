import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.CutGenus
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Slab
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerProdFinite

/-!
# The plus part of the edge split at the rim

When the edge, the rim and the sutures have their Euler characteristics, so have the plus part of
the rim, the plus part of the edge off a slab about the rim, and `R₊`, and the last is the
difference of the second and the first.

## Main results

* `Canon.Sutured.CutCollar.exists_split_rPlus`
-/

noncomputable section

open Set Function Topology Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace Canon.Sutured.CutCollar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] {P : Piece N} {φ : N → ℂ} (C : CutCollar P φ)

omit [T2Space N] in
/-- The window is kept by the lines of the band, so is the complement of a slab in it. -/
theorem band_notMem_slab {J : Set ℝ} (hJ : J ⊆ Ioo (-1) 1) {a : P.sutures}
    {s : Ioo (-1 : ℝ) 1} (s' : Ioo (-1 : ℝ) 1) (h : C.band (a, s) ∉ C.slab J) :
    C.band (a, s') ∉ C.slab J := fun h' => h (C.band_mem_slab hJ s h')

/-- The Euler characteristics of the plus parts. -/
theorem exists_split_rPlus (hφ : P.IsSheet φ) {e : ℤ} (hE : HasEulerChar P.edge e)
    (hrim : HasEulerChar (P.rim φ) 0) (hsut : HasEulerChar P.sutures 0)
    (hfin : (P.rim φ ∩ P.sutures).Finite) :
    ∃ ℓ b : ℤ, HasEulerChar ↥{l : P.rim φ | C.margin / 4 ≤ P.sign l.1} ℓ ∧
      HasEulerChar ↥((C.slab (Ico (-(1 / 4)) (3 / 8)))ᶜ ∩ {x | C.margin / 4 ≤ P.sign x.1}) b ∧
      HasEulerChar P.rPlus (b - ℓ) := by
  classical
  have := compactSpace_rim hφ
  have hm := C.margin_pos
  have hσ : Continuous fun x : P.edge => P.sign x.1 :=
    P.continuous_sign.comp continuous_subtype_val
  -- the two halves of the sign, meeting in the band
  set U : Set P.edge := {x | -(C.margin / 8) < P.sign x.1}
  set V : Set P.edge := {x | P.sign x.1 < C.margin / 8}
  have hU : IsOpen U := isOpen_lt continuous_const hσ
  have hV : IsOpen V := isOpen_lt hσ continuous_const
  have hUV : ∀ x : P.edge, x ∈ U ∨ x ∈ V := fun x => by
    rcases lt_or_ge (P.sign x.1) (C.margin / 8) with h | h
    exacts [Or.inr h, Or.inl (show -(C.margin / 8) < P.sign x.1 by linarith)]
  set K : Set (Ioo (-1 : ℝ) 1) := {s | -(1 / 8) < s.1 ∧ s.1 < 1 / 8}
  have hKo : OrdConnected K :=
    ⟨fun a ha b hb x hx =>
      ⟨lt_of_lt_of_le ha.1 (Subtype.coe_le_coe.2 hx.1),
        lt_of_le_of_lt (Subtype.coe_le_coe.2 hx.2) hb.2⟩⟩
  have hKne : K.Nonempty := ⟨⟨0, by norm_num⟩, by norm_num [K]⟩
  have hmid : U ∩ V = C.band '' univ ×ˢ K := by
    ext x
    constructor
    · rintro ⟨h1 : -(C.margin / 8) < P.sign x.1, h2 : P.sign x.1 < C.margin / 8⟩
      obtain ⟨⟨a, s⟩, rfl⟩ := C.mem_range_band x (abs_lt.2 ⟨by linarith, by linarith⟩)
      rw [C.sign_band] at h1 h2
      exact ⟨(a, s), ⟨mem_univ _, by constructor <;> nlinarith⟩, rfl⟩
    · rintro ⟨⟨a, s⟩, ⟨-, h1, h2⟩, rfl⟩
      simp only [U, V, mem_inter_iff, mem_ofPred_eq, C.sign_band]
      constructor <;> nlinarith
  have hpushU : ∀ {Z : Set P.edge}, (∀ a s s', C.band (a, s) ∈ Z → C.band (a, s') ∈ Z) →
      ∀ {χ : ℤ}, HasEulerChar ↥(Z ∩ U) χ ↔
        HasEulerChar ↥(Z ∩ {x | C.margin / 4 ≤ P.sign x.1}) χ := fun {Z} hZ {χ} =>
    C.hasEulerChar_iff_of_band inter_subset_left
      (fun x hx => by
        have h : -(C.margin / 8) < P.sign x.1 := hx.2
        linarith)
      (fun x hx h => ⟨hx, show -(C.margin / 8) < P.sign x.1 by linarith⟩)
      fun a s s' h hss => ⟨hZ a s s' h.1, by
        have h2 : -(C.margin / 8) < P.sign (C.band (a, s)).1 := h.2
        show -(C.margin / 8) < P.sign (C.band (a, s')).1
        rw [C.sign_band] at h2 ⊢
        nlinarith⟩
  -- all of `R₊`
  obtain ⟨p, hp⟩ : ∃ p, HasEulerChar ↥(univ ∩ U : Set P.edge) p :=
    (HasEulerChar.of_cover_subset (A := univ) (U := univ ∩ U) (V := univ ∩ V) hU hV
      (inter_comm _ _) (inter_comm _ _)
      (fun x _ => (hUV x).imp (fun h => ⟨trivial, h⟩) fun h => ⟨trivial, h⟩)
      (by
        rw [univ_inter, univ_inter, hmid]
        exact (hsut.of_homeomorph (Homeomorph.Set.univ _).symm).image_prod
          C.isOpenEmbedding_band.isEmbedding hKo hKne)).2
      (hE.of_homeomorph (Homeomorph.Set.univ _).symm)
  have hR : HasEulerChar ↥(univ ∩ {x : P.edge | 0 ≤ P.sign x.1}) p :=
    (C.hasEulerChar_rPlus_inter_iff (Z := univ) fun _ _ _ _ => trivial).2
      ((hpushU (Z := univ) fun _ _ _ _ => trivial).1 hp)
  -- the plus part of the rim
  set W : Set P.edge := C.slab (Ioo (-(1 / 2)) (1 / 2))
  have hWsub : Ioo (-(1 / 2) : ℝ) (1 / 2) ⊆ Ioo (-1) 1 := Ioo_subset_Ioo (by norm_num) (by norm_num)
  have hWband : ∀ a s s', C.band (a, s) ∈ W → C.band (a, s') ∈ W := fun a s s' h =>
    C.band_mem_slab hWsub s' h
  have hWo : IsOpen W := C.isOpen_slab hφ isOpen_Ioo
  set H : Set (Ioo (-1 : ℝ) 1) := Subtype.val ⁻¹' Ioo (-(1 / 2)) (1 / 2)
  have hHo : OrdConnected H :=
    ⟨fun a ha b hb x hx => ⟨lt_of_lt_of_le ha.1 hx.1, lt_of_le_of_lt hx.2 hb.2⟩⟩
  have hHne : H.Nonempty := ⟨⟨0, by norm_num⟩, by norm_num [H]⟩
  set A : Set P.sutures := {a | C.band (a, ⟨0, by norm_num⟩) ∈ W}
  obtain ⟨n, hA⟩ : ∃ n, HasEulerChar A n := by
    set Cr : Set (P.rim φ) := {l | P.sign l.1 = 0}
    have hCr : Cr.Finite := Set.Finite.of_finite_image
      (hfin.subset (image_subset_iff.2 fun l hl => ⟨l.2, l.2.1, hl⟩))
      Subtype.val_injective.injOn
    have := hCr.to_subtype
    have h1 : HasEulerChar Cr (Nat.card Cr * 1) :=
      ((hasEulerChar_of_contractible (X := Unit)).prod_finite Cr).of_homeomorph
        (Homeomorph.uniqueProd Unit Cr)
    have h2 := h1.image_prod C.isOpenEmbedding_window.isEmbedding hHo hHne
    have hzero : C.window '' Cr ×ˢ H = (fun a => C.band (a, ⟨0, by norm_num⟩)) '' A := by
      ext x
      constructor
      · rintro ⟨⟨l, s⟩, ⟨hl : P.sign l.1 = 0, hs⟩, rfl⟩
        have hx : P.sign (C.window (l, s)).1 = 0 := by
          rw [C.sign_window_eq l s (by rw [hl, abs_zero]; exact hm), hl]
        refine ⟨⟨(C.window (l, s)).1, (C.window (l, s)).2, hx⟩, ?_, ?_⟩
        · show C.band (_, _) ∈ W
          rw [show C.band (⟨(C.window (l, s)).1, (C.window (l, s)).2, hx⟩, ⟨0, by norm_num⟩) =
            C.window (l, s) from Subtype.ext (C.band_zero _)]
          exact C.window_mem_slab_iff.2 hs
        · exact Subtype.ext (C.band_zero _)
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨l, s, he, hs⟩ := C.exists_eq_window_of_mem_slab hWsub ha
        refine ⟨(l, s), ⟨?_, hs⟩, he⟩
        have h0 : P.sign (C.window (l, s)).1 = 0 := by rw [he, C.sign_band, mul_zero]
        show P.sign l.1 = 0
        rcases lt_or_ge |P.sign l.1| C.margin with h | h
        · rwa [C.sign_window_eq l s h] at h0
        · rcases le_abs'.1 h with h' | h'
          · linarith [C.sign_window_le l s h']
          · linarith [C.margin_le_sign_window l s h']
    have hemb : IsEmbedding fun a : P.sutures => C.band (a, ⟨0, by norm_num⟩) :=
      C.isOpenEmbedding_band.isEmbedding.comp (isEmbedding_prodMkLeft _)
    exact ⟨_, (h2.of_homeomorph (Homeomorph.setCongr hzero)).of_homeomorph
      (hemb.homeomorphImage A).symm⟩
  have hWmid : (W ∩ U) ∩ (W ∩ V) = C.band '' A ×ˢ K := by
    rw [← inter_inter_distrib_left, hmid]
    ext x
    constructor
    · rintro ⟨hx, ⟨a, s⟩, ⟨-, hs⟩, rfl⟩
      exact ⟨(a, s), ⟨hWband a s _ hx, hs⟩, rfl⟩
    · rintro ⟨⟨a, s⟩, ⟨ha, hs⟩, rfl⟩
      exact ⟨hWband a _ s ha, (a, s), ⟨trivial, hs⟩, rfl⟩
  have hW0 : HasEulerChar W 0 := by
    show HasEulerChar ↥(C.slab (Ioo (-(1 / 2)) (1 / 2))) 0
    rw [C.slab_eq_image hWsub]
    exact (hrim.of_homeomorph (Homeomorph.Set.univ _).symm).image_prod
      C.isOpenEmbedding_window.isEmbedding hHo hHne
  obtain ⟨ℓ, hℓ⟩ := (HasEulerChar.of_cover_subset (A := W) (U := W ∩ U) (V := W ∩ V) hU hV
    (inter_comm _ _) (inter_comm _ _)
    (fun x hx => (hUV x).imp (fun h => ⟨hx, h⟩) fun h => ⟨hx, h⟩)
    (by rw [hWmid]; exact hA.image_prod C.isOpenEmbedding_band.isEmbedding hKo hKne)).2 hW0
  replace hℓ := (hpushU hWband).1 hℓ
  have hL : HasEulerChar ↥{l : P.rim φ | C.margin / 4 ≤ P.sign l.1} ℓ := by
    have hv : |C.margin / 4| < C.margin / 2 := by rw [abs_of_pos (by linarith)]; linarith
    have hmem : ∀ l : P.rim φ, C.window (l, ⟨0, by norm_num⟩) ∈ W := fun l =>
      C.window_mem_slab_iff.2 (by norm_num)
    -- a product with an interval has only one value
    have hprod : C.window '' {l : P.rim φ | C.margin / 4 ≤ P.sign l.1} ×ˢ H =
        W ∩ {x | C.margin / 4 ≤ P.sign x.1} := by
      ext x
      constructor
      · rintro ⟨⟨l, s⟩, ⟨hl, hs⟩, rfl⟩
        exact ⟨C.window_mem_slab_iff.2 hs, (C.le_sign_window_iff hv l s).2 hl⟩
      · rintro ⟨hx, hx'⟩
        obtain ⟨l, s, rfl, hs⟩ := C.exists_eq_window_of_mem_slab hWsub hx
        exact ⟨(l, s), ⟨(C.le_sign_window_iff hv l s).1 hx', hs⟩, rfl⟩
    have : ContractibleSpace H := by
      refine (Homeomorph.contractibleSpace_iff ?_).2
        ((convex_Ioo (-(1 / 2) : ℝ) (1 / 2)).contractibleSpace ⟨0, by norm_num⟩)
      exact
        { toFun := fun s => ⟨s.1.1, s.2⟩
          invFun := fun s => ⟨⟨s.1, hWsub s.2⟩, s.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have h' := (hℓ.of_homeomorph (Homeomorph.setCongr hprod.symm)).of_homeomorph
      (C.isOpenEmbedding_window.isEmbedding.homeomorphImage _).symm
    have e : (↥{l : P.rim φ | C.margin / 4 ≤ P.sign l.1} × H) ≃ₜ
        ↥({l : P.rim φ | C.margin / 4 ≤ P.sign l.1} ×ˢ H) := (Homeomorph.Set.prod _ _).symm
    exact (h'.of_homeomorph e.symm).of_homotopyEquiv
      (((ContinuousMap.HomotopyEquiv.refl _).prodCongr
        (ContractibleSpace.hequiv (Y := Unit) (X := H)).some).trans
        (Homeomorph.prodUnique _ Unit).toHomotopyEquiv)
  -- `R₊` off a slab and in it
  set R : Set P.edge := univ ∩ {x | 0 ≤ P.sign x.1}
  set G : Set P.edge := C.slab (Icc (-(1 / 4)) (1 / 4))
  have hGsub : Icc (-(1 / 4) : ℝ) (1 / 4) ⊆ Ioo (-1) 1 := Icc_subset_Ioo (by norm_num) (by norm_num)
  have hGc : IsClosed G := C.isClosed_slab hφ (by norm_num) (by norm_num)
  set S₁ : Set P.edge := C.slab (Ioo (-(1 / 2)) (-(1 / 4)))
  set S₂ : Set P.edge := C.slab (Ioo (1 / 4) (1 / 2))
  have hpart : ∀ {J : Set ℝ}, J ⊆ Ioo (-1) 1 → OrdConnected J → J.Nonempty →
      HasEulerChar ↥(C.slab J ∩ {x | 0 ≤ P.sign x.1}) ℓ := fun {J} hJ hJo hne =>
    (C.hasEulerChar_rPlus_inter_iff fun a s s' h => C.band_mem_slab hJ s' h).2
      (C.hasEulerChar_slab_inter hJ hJo hne hL)
  have hover : HasEulerChar ↥((R ∩ W) ∩ (R ∩ Gᶜ)) (ℓ + ℓ) := by
    have hset : (R ∩ W) ∩ (R ∩ Gᶜ) =
        (S₁ ∩ {x | 0 ≤ P.sign x.1}) ∪ (S₂ ∩ {x | 0 ≤ P.sign x.1}) := by
      ext x
      simp only [R, W, G, S₁, S₂, slab, mem_inter_iff, mem_union, mem_compl_iff, mem_ofPred_eq,
        mem_univ, true_and, mem_Ioo, mem_Icc, not_and, not_le]
      constructor
      · rintro ⟨⟨hσ', hre, h1, h2⟩, -, h3⟩
        rcases lt_or_ge ((φ x.1).im / C.width) (-(1 / 4)) with h | h
        · exact Or.inl ⟨⟨hre, h1, h⟩, hσ'⟩
        · exact Or.inr ⟨⟨hre, h3 hre h, h2⟩, hσ'⟩
      · rintro (⟨⟨hre, h1, h2⟩, hσ'⟩ | ⟨⟨hre, h1, h2⟩, hσ'⟩)
        · exact ⟨⟨hσ', hre, h1, by linarith⟩, hσ', fun _ h => absurd h (not_le.2 h2)⟩
        · exact ⟨⟨hσ', hre, by linarith, h2⟩, hσ', fun _ _ => h1⟩
    rw [hset]
    have h1 := hpart (J := Ioo (-(1 / 2)) (-(1 / 4)))
      (Ioo_subset_Ioo (by norm_num) (by norm_num)) ordConnected_Ioo ⟨-(3 / 8), by norm_num⟩
    have h2 := hpart (J := Ioo (1 / 4) (1 / 2))
      (Ioo_subset_Ioo (by norm_num) (by norm_num)) ordConnected_Ioo ⟨3 / 8, by norm_num⟩
    set D : Set P.edge := (S₁ ∩ {x | 0 ≤ P.sign x.1}) ∪ (S₂ ∩ {x | 0 ≤ P.sign x.1})
    refine HasEulerChar.of_disjoint (X := D) (U := Subtype.val ⁻¹' S₁) (V := Subtype.val ⁻¹' S₂)
      ((C.isOpen_slab hφ isOpen_Ioo).preimage continuous_subtype_val)
      ((C.isOpen_slab hφ isOpen_Ioo).preimage continuous_subtype_val)
      (eq_univ_of_forall fun x => x.2.imp (fun h => h.1) fun h => h.1)
      (disjoint_left.2 fun x h h' => lt_irrefl (0 : ℝ) (by linarith [h.2.2, h'.2.1]))
      (h1.of_homeomorph ((subsetHomeomorph subset_union_left).trans (Homeomorph.setCongr ?_)))
      (h2.of_homeomorph ((subsetHomeomorph subset_union_right).trans (Homeomorph.setCongr ?_)))
    · ext x
      exact ⟨fun h => h.1, fun h => ⟨h, x.2.elim (fun e => e.2) fun e => e.2⟩⟩
    · ext x
      exact ⟨fun h => h.1, fun h => ⟨h, x.2.elim (fun e => e.2) fun e => e.2⟩⟩
  have hRW : HasEulerChar ↥(R ∩ W) ℓ := by
    rw [show R ∩ W = C.slab (Ioo (-(1 / 2)) (1 / 2)) ∩ {x | 0 ≤ P.sign x.1} from
      Set.ext fun x => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨trivial, h.2⟩, h.1⟩⟩]
    exact hpart hWsub ordConnected_Ioo ⟨0, by norm_num⟩
  have hcov := HasEulerChar.of_cover_subset (A := R) (U := R ∩ Gᶜ) (V := R ∩ W)
    hGc.isOpen_compl hWo (inter_comm _ _) (inter_comm _ _)
    (fun x hx => by
      by_cases h : x ∈ G
      · exact Or.inr ⟨hx, h.1, Icc_subset_Ioo (by norm_num) (by norm_num) h.2⟩
      · exact Or.inl ⟨hx, h⟩)
    (by rw [inter_comm]; exact hover)
  obtain ⟨q, hq⟩ := hcov.2 hR
  have hsum := hcov.1 hq hRW
  -- the slab widened to the right
  set F : Set P.edge := C.slab (Ico (-(1 / 4)) (3 / 8))
  have hFsub : Ico (-(1 / 4) : ℝ) (3 / 8) ⊆ Ioo (-1) 1 := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  set half : P.rim φ × Ioo (-1 : ℝ) 1 → P.edge := fun p =>
    C.window (p.1, ⟨(p.2.1 + 1) / 2, by linarith [p.2.2.1], by linarith [p.2.2.2]⟩)
  have hhalf : IsOpenEmbedding half := by
    let g : Ioo (-1 : ℝ) 1 → Ioo (-1 : ℝ) 1 := fun s =>
      ⟨(s.1 + 1) / 2, by linarith [s.2.1], by linarith [s.2.2]⟩
    show IsOpenEmbedding (C.window ∘ Prod.map id g)
    refine C.isOpenEmbedding_window.comp (IsOpenEmbedding.id.prodMap ?_)
    refine IsOpenEmbedding.of_comp _ isOpen_Ioo.isOpenEmbedding_subtypeVal ?_
    exact (((Homeomorph.addRight (1 : ℝ)).trans
      (Homeomorph.mulRight₀ (2⁻¹ : ℝ) (by norm_num))).isOpenEmbedding
      ).comp isOpen_Ioo.isOpenEmbedding_subtypeVal
  have hout : HasEulerChar ↥(Fᶜ ∩ {x | C.margin / 4 ≤ P.sign x.1}) q := by
    refine (C.hasEulerChar_rPlus_inter_iff fun a s s' h => C.band_notMem_slab hFsub s' h).1 ?_
    have hpush := hasEulerChar_push_iff hhalf (X := R ∩ Gᶜ)
      ⟨-(1 / 4), by norm_num⟩ ⟨-(1 / 2), by norm_num⟩ (χ := q) (fun p hp _ => by
        by_contra hlt
        refine hp.2 (C.window_mem_slab_iff.2 ?_)
        have h1 := p.2.2.1
        have h2 : p.2.1 < -(1 / 2) := not_le.1 hlt
        constructor <;> simp only <;> linarith)
      (fun l s s' hs hb hss hsa => by
        refine ⟨⟨trivial, ?_⟩, ?_⟩
        · have h0 : (0 : ℝ) ≤ P.sign (half (l, s)).1 := hs.1.2
          show (0 : ℝ) ≤ P.sign (half (l, s')).1
          have hz : |(0 : ℝ)| < C.margin / 2 := by rw [abs_zero]; linarith
          exact (C.le_sign_window_iff hz l _).2 ((C.le_sign_window_iff hz l _).1 h0)
        · intro hG
          refine hs.2 (C.window_mem_slab_iff.2 ⟨?_, ?_⟩)
          · show -(1 / 4) ≤ (s.1 + 1) / 2
            linarith [s.2.1]
          · have h3 : (s'.1 + 1) / 2 ≤ 1 / 4 := (C.window_mem_slab_iff.1 hG).2
            show (s.1 + 1) / 2 ≤ 1 / 4
            have h4 : s.1 ≤ s'.1 := hss
            linarith)
    rw [show Fᶜ ∩ {x | 0 ≤ P.sign x.1} =
      (R ∩ Gᶜ) \ half '' {p | p.2 < (⟨-(1 / 4), by norm_num⟩ : Ioo (-1 : ℝ) 1)} from
      Set.ext fun x => ⟨fun hx => ⟨⟨⟨trivial, hx.2⟩, fun h => hx.1 ⟨h.1,
          ⟨h.2.1, lt_of_le_of_lt h.2.2 (by norm_num)⟩⟩⟩, ?_⟩, fun hx => ⟨?_, hx.1.1.2⟩⟩]
    · exact hpush.2 hq
    · rintro ⟨⟨l, s⟩, hs, rfl⟩
      have h1 : s.1 < -(1 / 4) := hs
      exact hx.1 (C.window_mem_slab_iff.2
        ⟨by simp only; linarith [s.2.1], by simp only; linarith⟩)
    · intro hF
      obtain ⟨l, s, rfl, hs⟩ := C.exists_eq_window_of_mem_slab hFsub hF
      rcases le_or_gt s.1 (1 / 4) with h | h
      · exact hx.1.2 (C.window_mem_slab_iff.2 ⟨hs.1, h⟩)
      · refine hx.2 ⟨(l, ⟨2 * s.1 - 1, by linarith, by linarith [s.2.2]⟩), ?_, ?_⟩
        · show 2 * s.1 - 1 < -(1 / 4)
          linarith [hs.2]
        · simp only [half]
          congr 2
          exact Subtype.ext (by ring)
  refine ⟨ℓ, q, hL, hout, ?_⟩
  rw [show q - ℓ = q + ℓ - (ℓ + ℓ) by ring]
  exact hsum.of_homeomorph
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, trivial, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end Canon.Sutured.CutCollar

end
