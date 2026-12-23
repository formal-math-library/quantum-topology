/-
Nearly conformal homeomorphisms of smooth curves, and those of a family.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Transport
import Canon.Lemmas.StableMappingClass.Moduli.Family.Trivialisation
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Pieces
import Canon.Lemmas.StableMappingClass.Recon.Framed.Family

/-!
# Nearly conformal maps of marked curves

A homeomorphism of marked smooth curves which is continuously differentiable, respects the marks
and has dilatation at most `ε` puts the second curve nearly within the first outside every
radius.  In a ball family the fibres near a given one are images of it by such maps, tending to
its inclusion in the total space, for every positive `ε`.

## Main definitions

* `StableMappingClass.Recon.IsMarkedNearlyConformal`.

## Main results

* `StableMappingClass.Recon.IsMarkedNearlyConformal.isNearlyWithinBy`.
* `StableMappingClass.Recon.BallFamilyData.exists_trivialising`.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {g n d : ℕ}

/-- A homeomorphism of curves, continuously differentiable, taking the marks to the marks, of
dilatation at most `ε`. -/
def IsMarkedNearlyConformal {C D : StableNodalCurve g n} (ε : ℝ)
    (h : C.carrier → D.carrier) : Prop :=
  IsHomeomorph h ∧ ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h ∧ HasDilatationLE h univ ε ∧
    ∀ i, h (C.mark i) = D.mark i

variable {C D : StableNodalCurve g n} {ε : ℝ} {h : C.carrier → D.carrier}

/-- **Such a curve is nearly within the first**, outside every radius. -/
theorem IsMarkedNearlyConformal.isNearlyWithinBy (hh : IsMarkedNearlyConformal ε h)
    (hC : C.nodes = 0) (hD : D.nodes = 0)
    {z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ}
    (hz : IsCoordinateSystem (specialPoint C) z) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    IsNearlyWithinBy z r ε D h := by
  obtain ⟨hhom, hc, hdil, hmark⟩ := hh
  obtain ⟨U, neck, cap, -, -, -, -, -, hfree, -, hcap, hdisj, hcov⟩ :=
    isNearlyWithinBy_id hz hr hr1 le_rfl
  simp only [image_id] at hfree hcap hcov
  have hinj := hhom.bijective.injective
  have hspec : h '' (C.branchSet ∪ range C.mark) = D.branchSet ∪ range D.mark := by
    rw [branchSet_eq_empty hC, branchSet_eq_empty hD, empty_union, empty_union, ← range_comp]
    exact congrArg range (funext hmark)
  have hne : ∀ k : Fin C.nodes, False := fun k => (Fin.cast hC k).elim0
  refine ⟨univ, fun k => h '' neck k, fun i => h '' cap i, isOpen_univ, subset_univ _,
    hc.contMDiffOn, hinj.injOn, hdil.mono (subset_univ _) le_rfl, ?_,
    fun k => (hne k).elim, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← hspec]
    exact (disjoint_image_iff hinj).2 hfree
  · obtain ⟨a, ha, hr, hs, h0, hsp⟩ := (hcap i).1
    refine ⟨(ContinuousMap.mk h hhom.continuous).comp a, hinj.comp ha, ?_, ?_, ?_, ?_⟩
    · beta_reduce
      rw [← hr, ← range_comp]; rfl
    · rw [← hs, ← image_comp]; rfl
    · exact (congrArg h h0).trans (hmark i)
    · rw [← hspec, ← image_inter hinj, hsp, image_singleton, hmark]
  · rw [← image_inter hinj, (hcap i).2]
  · rintro (k | i) (l | j) hst
    exacts [(hne k).elim, (hne k).elim, (hne l).elim, (disjoint_image_iff hinj).2 (hdisj hst)]
  · rw [← image_iUnion, ← image_iUnion, ← image_union, ← image_union, hcov, image_univ,
      hhom.bijective.surjective.range_eq]

/-- **Trivialising maps.**  The fibres near a given one are its images by nearly conformal maps,
which tend to its inclusion and take neighbourhoods of its points onto nearby points. -/
theorem BallFamilyData.exists_trivialising (B : BallFamilyData g n d) (b₀ : BallBase d) :
    ∃ ψ : ∀ b, (B.curve b₀).carrier → (B.curve b).carrier,
      (∀ ε > (0 : ℝ), ∀ᶠ b in 𝓝 b₀, IsMarkedNearlyConformal ε (ψ b)) ∧
      (∀ x, Tendsto (fun p : BallBase d × (B.curve b₀).carrier => B.incl p.1 (ψ p.1 p.2))
        (𝓝 (b₀, x)) (𝓝 (B.incl b₀ x))) ∧
      ∀ x, ∀ V ∈ 𝓝 x, ∃ N ∈ 𝓝 (B.incl b₀ x), ∀ᶠ b in 𝓝 b₀,
        ∀ y, B.incl b y ∈ N → y ∈ ψ b '' V := by
  classical
  have hb₀ : ‖(b₀ : Fin d → ℂ)‖ < 1 := mem_ball_zero_iff.1 b₀.2
  set R : ℝ := (1 - ‖(b₀ : Fin d → ℂ)‖) / 2 with hRdef
  have hR : 0 < R := by rw [hRdef]; linarith
  have hsub : closedBall (b₀ : Fin d → ℂ) R ⊆ ball 0 1 :=
    closedBall_subset_ball' (by rw [dist_zero_right, hRdef]; linarith)
  have := fun b => (B.curve b).compactSpace
  have : ∀ b, Nonempty (B.curve b).carrier := fun b =>
    (B.curve b).connected.toNonempty.elim fun z => ⟨z.out⟩
  obtain ⟨δ, hδ, ρ, hρc, hρ₀, hρs, hρε⟩ := exists_trivialisation (V := Fin (d + 1) → ℂ)
    (σ := Fin n) (i := B.incl) (pt := fun b : BallBase d => (b : Fin d → ℂ))
    (q := fun b => (B.curve b).mark) (s := B.sect) hR B.mdifferentiable_proj (by simp)
    (fun x _ => B.surjective_mfderiv x) (B.isCompact_preimage _ (isCompact_closedBall _ _) hsub)
    (fun j => ⟨(B.isSection_sect j).1.mono (ball_subset_closedBall.trans hsub),
      fun b hb => (B.isSection_sect j).2 b (hsub (ball_subset_closedBall hb))⟩)
    (fun i j hij => (B.curve b₀).injective_mark ((B.isFibre_incl b₀).2.1
      (((B.isFibre_incl b₀).2.2.2.2 i).trans (hij.trans ((B.isFibre_incl b₀).2.2.2.2 j).symm))))
    B.isFibre_incl (b₁ := b₀) rfl
  have hproj : ∀ b y, B.proj (B.incl b y) = (b : Fin d → ℂ) := fun b y =>
    (B.isFibre_incl b).2.2.2.1.subset (mem_range_self y)
  have hdef : ∀ b, ∃ f : (B.curve b₀).carrier → (B.curve b).carrier,
      ∀ e : (B.curve b).carrier ≃ₜ (B.curve b₀).carrier,
        (∀ x, e x = ρ (B.incl b x)) → f = e.symm := fun b => by
    by_cases hb : ∃ e : (B.curve b).carrier ≃ₜ (B.curve b₀).carrier, ∀ x, e x = ρ (B.incl b x)
    · obtain ⟨e₁, he₁⟩ := hb
      exact ⟨e₁.symm, fun e he => by
        rw [show e = e₁ from Homeomorph.ext fun x => (he x).trans (he₁ x).symm]⟩
    · exact ⟨fun _ => Classical.arbitrary _,
        fun e he => (hb ⟨e, he⟩).elim⟩
  choose ψ hψ using hdef
  have hball : ∀ t > (0 : ℝ), ∀ᶠ b : BallBase d in 𝓝 b₀, (b : Fin d → ℂ) ∈ ball ↑b₀ t :=
    fun t ht => continuous_subtype_val.continuousAt.eventually_mem (ball_mem_nhds _ ht)
  have hgood : ∀ ε > (0 : ℝ), ∀ᶠ b in 𝓝 b₀, IsMarkedNearlyConformal ε (ψ b) ∧
      (∀ y, ψ b (ρ (B.incl b y)) = y) ∧ ∀ x, ρ (B.incl b (ψ b x)) = x := by
    intro ε hε
    obtain ⟨δ', hδ', hb'⟩ := hρε ε hε
    filter_upwards [hball δ' hδ', hball δ hδ] with b hb hbδ
    obtain ⟨e, he, hec, hed⟩ := hb' b hb
    rw [hψ b e he]
    refine ⟨⟨e.symm.isHomeomorph, hec, hed, fun i => ?_⟩, fun y => ?_, fun x => ?_⟩
    · rw [← hρs b hbδ i, ← he, e.symm_apply_apply]
    · rw [← he, e.symm_apply_apply]
    · rw [← he, e.apply_symm_apply]
  refine ⟨ψ, fun ε hε => (hgood ε hε).mono fun b hb => hb.1, fun x => ?_, fun x V hV => ?_⟩
  · rw [(nhds_basis_opens _).tendsto_right_iff]
    rintro W ⟨hxW, hW⟩
    set t : ℝ := min (δ / 2) R
    have ht : 0 < t := lt_min (half_pos hδ) hR
    set K : Set B.total := B.proj ⁻¹' closedBall ↑b₀ t \ W
    have hK : IsCompact K := (B.isCompact_preimage _ (isCompact_closedBall _ _)
      ((closedBall_subset_closedBall (min_le_right _ _)).trans hsub)).diff hW
    have hKδ : B.proj ⁻¹' closedBall ↑b₀ t ⊆ B.proj ⁻¹' ball ↑b₀ δ :=
      preimage_mono (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hδ)))
    have hc : ContinuousOn (fun y => (B.proj y, ρ y)) K :=
      B.mdifferentiable_proj.continuous.continuousOn.prodMk
        (hρc.continuousOn.mono (sdiff_subset.trans hKδ))
    have hnot : ((b₀ : Fin d → ℂ), x) ∉ (fun y => (B.proj y, ρ y)) '' K := by
      rintro ⟨y, ⟨-, hy⟩, he⟩
      obtain ⟨x', rfl⟩ := (B.isFibre_incl b₀).2.2.2.1.superset (congrArg Prod.fst he)
      have hx' : x' = x := (hρ₀ x').symm.trans (congrArg Prod.snd he)
      exact hy (hx' ▸ hxW)
    have hev : ∀ᶠ p : BallBase d × (B.curve b₀).carrier in 𝓝 (b₀, x),
        ((p.1 : Fin d → ℂ), p.2) ∉ (fun y => (B.proj y, ρ y)) '' K :=
      (by fun_prop : Continuous fun p : BallBase d × (B.curve b₀).carrier =>
        ((p.1 : Fin d → ℂ), p.2)).continuousAt (x := (b₀, x)) |>.eventually_mem
          ((hK.image_of_continuousOn hc).isClosed.isOpen_compl.mem_nhds hnot)
    filter_upwards [hev,
      continuous_fst.continuousAt.eventually ((hgood 1 one_pos).and (hball t ht))]
      with p hp ⟨⟨_, _, hp'⟩, hpt⟩
    by_contra hW'
    exact hp ⟨_, ⟨by rw [mem_preimage, hproj]; exact ball_subset_closedBall hpt, hW'⟩,
      Prod.ext (hproj _ _) (hp' p.2)⟩
  · have hopen : IsOpen (B.proj ⁻¹' ball (b₀ : Fin d → ℂ) δ) :=
      isOpen_ball.preimage B.mdifferentiable_proj.continuous
    have hmem : B.incl b₀ x ∈ B.proj ⁻¹' ball (b₀ : Fin d → ℂ) δ := by
      rw [mem_preimage, hproj]; exact mem_ball_self hδ
    refine ⟨_, (hρc.continuousOn.continuousAt (hopen.mem_nhds hmem)).preimage_mem_nhds
        (by rwa [hρ₀]),
      (hgood 1 one_pos).mono fun b hb y hy => ⟨_, hy, hb.2.1 y⟩⟩

end StableMappingClass.Recon
