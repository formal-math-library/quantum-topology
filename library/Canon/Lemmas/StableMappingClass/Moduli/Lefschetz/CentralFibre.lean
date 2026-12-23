/-
A retraction to the fibre of a Lefschetz fibration that is standard near the nodes.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.OfLe
import Canon.Lemmas.StableMappingClass.Moduli.Lefschetz.PlumbingChart
import Canon.Lemmas.StableMappingClass.Moduli.Lefschetz.Retract

/-!
# The central fibre of a Lefschetz fibration

Let a compact Riemann surface `X` be mapped onto the fibre of a Lefschetz fibration at `b₀`,
identifying the two branches of every node, and let plumbing charts `u v = t` at the nodes be
chosen.  A neighbourhood of the part of the fibre away from the nodes is mapped back to `X` by a
smooth map that near the boundary of this part is given by `u` and `v`, and that is constant along
given sections.

## Main definitions

* `StableMappingClass.Moduli.IsCentralFibre`
* `StableMappingClass.Moduli.PlumbingChart.shell`

## Main results

* `StableMappingClass.Moduli.IsCentralFibre.exists_retraction`
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {V P : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup P]
  [NormedSpace ℂ P] {E : Type*} [TopologicalSpace E] [ChartedSpace V E] {π : E → P} {b₀ : P}
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type*} {n : ℕ}

/-- The surface `X` is mapped by `i` onto the fibre of `π` at `b₀` and is embedded except that the
points `p (inl (k, false))` and `p (inl (k, true))` are identified.  In the plumbing chart `Γ k` at
the image of these points the two branches are the axes, with coordinates `z (inl (k, β))`. -/
structure IsCentralFibre (i : X → E) (p : (ι × Bool) ⊕ Fin n → X)
    (z : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ) (Γ : ι → PlumbingChart V π b₀) :
    Prop where
  isCoordinateSystem : IsCoordinateSystem p z
  mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) i
  range_eq : range i = π ⁻¹' {b₀}
  eq_of_eq : ∀ x y, i x = i y → x ∉ range (p ∘ Sum.inl) → x = y
  surjective : ∀ x ∉ range (p ∘ Sum.inl), Surjective (mfderiv 𝓘(ℂ, V) 𝓘(ℂ, P) π (i x))
  mem_source : ∀ k β w, ‖w‖ ≤ 1 → i ((z (.inl (k, β))).symm w) ∈ (Γ k).source
  val_eq : ∀ k β w, ‖w‖ ≤ 1 → (Γ k).val (i ((z (.inl (k, β))).symm w)) = Pi.single β w
  disjoint : Pairwise (Disjoint on fun k => (Γ k).source)

namespace PlumbingChart

variable (Γ : PlumbingChart V π b₀)

/-- The points near the circle of radius `r` on one branch. -/
def shell (β : Bool) (r : ℝ) : Set E :=
  {y ∈ Γ.source | Γ.val y ∈ {u | r / 2 ≤ ‖u β‖ ∧ ‖u β‖ ≤ 2 * r ∧ ‖u !β‖ ≤ r / 4} ∧
    π y ∈ closedBall b₀ (Γ.radius / 2)}

omit [NormedSpace ℂ P] in
/-- The shells are compact. -/
theorem isCompact_shell [ProperSpace P] (β : Bool) {r : ℝ} (hr : 2 * r ≤ 1) :
    IsCompact (Γ.shell β r) := by
  refine Γ.isCompact_piece ?_ (fun u hu => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun β' => ?_)
    (half_lt_self Γ.radius_pos)
  · have hβ : ∀ β, Continuous fun u : Bool → ℂ => ‖u β‖ := fun β => (continuous_apply β).norm
    exact (isClosed_le continuous_const (hβ β)).inter ((isClosed_le (hβ β) continuous_const).inter
      (isClosed_le (hβ !β) continuous_const))
  · obtain rfl | rfl : β' = β ∨ β' = !β := by cases β <;> cases β' <;> simp
    · exact hu.2.1.trans hr
    · exact hu.2.2.trans (by linarith)

end PlumbingChart

namespace IsCentralFibre

variable {i : X → E} {p : (ι × Bool) ⊕ Fin n → X}
  {z : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ} {Γ : ι → PlumbingChart V π b₀}

/-- The points of the fibre in a plumbing chart are on one of the two axes. -/
theorem exists_eq_symm (H : IsCentralFibre i p z Γ) {k : ι} {y : E} (hy : y ∈ (Γ k).source)
    (hb : π y = b₀) (h : ‖(Γ k).val y‖ ≤ 1) :
    ∃ β w, ‖w‖ ≤ 1 ∧ (Γ k).val y = Pi.single β w ∧ y = i ((z (.inl (k, β))).symm w) := by
  have h0 : (Γ k).coord false y * (Γ k).coord true y = 0 := by
    rw [(Γ k).mul_coord y hy, hb, (Γ k).smoothing_centre]
  obtain ⟨β, hβ⟩ : ∃ β, (Γ k).val y = Pi.single β ((Γ k).val y β) := by
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact ⟨true, funext fun β => by cases β <;> simp [PlumbingChart.val, h0]⟩
    · exact ⟨false, funext fun β => by cases β <;> simp [PlumbingChart.val, h0]⟩
  have hw : ‖(Γ k).val y β‖ ≤ 1 := (norm_le_pi_norm _ β).trans h
  refine ⟨β, (Γ k).val y β, hw, hβ, (Γ k).ext _ hy _ (H.mem_source k β _ hw) (fun β' => ?_) ?_⟩
  · exact congrFun (hβ.trans (H.val_eq k β _ hw).symm) β'
  · rw [hb]
    exact (H.range_eq.subset (mem_range_self _)).symm

omit [ChartedSpace ℂ X] in
/-- The points of the surface other than the branches form an open set. -/
theorem isOpen_compl_branches [T1Space X] [Finite ι] : IsOpen (range (p ∘ Sum.inl))ᶜ :=
  (Set.finite_range _).isClosed.isOpen_compl

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ P] [T2Space E] [IsManifold 𝓘(ℂ, V) ω E]
  [RiemannSurface X] [Finite ι]

omit [T2Space E] in
/-- Near a mark there is a smooth map to the surface that is constant along a section. -/
theorem exists_retraction_mark (H : IsCentralFibre i p z Γ)
    (hπ : MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, P) π)
    (hdim : Module.finrank ℂ V = Module.finrank ℂ P + 1) {s : P → E} {B : Set P} (hB : IsOpen B)
    (hb₀ : b₀ ∈ B) (hs : MDifferentiableOn 𝓘(ℂ, P) 𝓘(ℂ, V) s B) (hπs : ∀ b ∈ B, π (s b) = b)
    {x₀ : X} (hx₀ : x₀ ∉ range (p ∘ Sum.inl)) (hsx : s b₀ = i x₀) {N : Set E} (hN : N ∈ 𝓝 (i x₀)) :
    ∃ O ⊆ N, IsOpen O ∧ ∃ g : E → X, ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ g O ∧
      (∀ x ∉ range (p ∘ Sum.inl), i x ∈ O → g (i x) = x) ∧
      ∃ δ > (0 : ℝ), closedBall b₀ δ ⊆ B ∧ ∀ b ∈ closedBall b₀ δ, s b ∈ O ∧ g (s b) = x₀ := by
  obtain ⟨Ψ, hsΨ, hΨN, hΨs, hΨ0, hΨd, -, -⟩ := exists_sectionDiscChart isOpen_interior
    (hπ.mdifferentiableOn (s := interior N)) hB hs hπs hb₀
    (by rw [hsx]; exact mem_interior_iff_mem_nhds.2 hN) (by rw [hsx]; exact H.surjective _ hx₀) hdim
  have hπi : ∀ x, π (i x) = b₀ := fun x => H.range_eq.subset (mem_range_self x)
  obtain ⟨ψ, hψ, hψs, hψe, -⟩ := exists_sliceCoordinate (S := (range (p ∘ Sum.inl))ᶜ) hΨd
    (fun y hy => (hΨs y hy).2.1) isOpen_compl_branches (H.mdifferentiable.mdifferentiableOn)
    (fun x hx y _ h => H.eq_of_eq x y h hx) (fun x _ => hπi x) hx₀ (by rwa [← hsx])
  have hu : MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ) (fun y => (Ψ y).1) Ψ.source :=
    differentiable_fst.mdifferentiable.comp_mdifferentiableOn hΨd
  have hO : IsOpen (Ψ.source ∩ (fun y => (Ψ y).1) ⁻¹' ψ.target) :=
    hu.continuousOn.isOpen_inter_preimage Ψ.open_source ψ.open_target
  have hx₀ψ : x₀ ∈ ψ.source := hψs ▸ ⟨hx₀, by rwa [mem_preimage, ← hsx]⟩
  have hψ0 : ψ x₀ = 0 := by rw [hψe, ← hsx, hΨ0]
  have h0 : (0 : ℂ) ∈ ψ.target := hψ0 ▸ ψ.map_source hx₀ψ
  refine ⟨_, inter_subset_left.trans (hΨN.trans interior_subset), hO, fun y => ψ.symm (Ψ y).1,
    contMDiffOn_real_of_mdifferentiableOn hO
      (((contMDiffOn_symm_of_mem_maximalAtlas hψ).mdifferentiableOn (by simp)).comp
        (hu.mono inter_subset_left) fun y hy => hy.2), fun x hx hxO => ?_, ?_⟩
  · change ψ.symm (Ψ (i x)).1 = x
    rw [← hψe, ψ.left_inv (hψs ▸ ⟨hx, hxO.1⟩)]
  · have hev : B ∩ s ⁻¹' Ψ.source ∈ 𝓝 b₀ :=
      (hs.continuousOn.isOpen_inter_preimage hB Ψ.open_source).mem_nhds ⟨hb₀, hsΨ⟩
    obtain ⟨δ, hδ, hδB⟩ := nhds_basis_closedBall.mem_iff.1 hev
    refine ⟨δ, hδ, fun b hb => (hδB hb).1, fun b hb => ?_⟩
    obtain ⟨hbB, hbΨ⟩ := hδB hb
    have h1 : (Ψ (s b)).1 = 0 := (hΨs _ hbΨ).2.2.2 (by rw [hπs b hbB])
    refine ⟨⟨hbΨ, ?_⟩, ?_⟩
    · rw [mem_preimage, h1]
      exact h0
    · change ψ.symm (Ψ (s b)).1 = x₀
      rw [h1, ← hψ0, ψ.left_inv hx₀ψ]

variable [CompactSpace X] [Nonempty X] [SigmaCompactSpace E]

/-- **A retraction that is standard near the nodes** and constant along the sections. -/
theorem exists_retraction (H : IsCentralFibre i p z Γ) (hπ : MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, P) π)
    (hdim : Module.finrank ℂ V = Module.finrank ℂ P + 1) {σ : Fin n → P → E} {B : Set P}
    (hB : IsOpen B) (hb₀ : b₀ ∈ B) (hσ : ∀ m, MDifferentiableOn 𝓘(ℂ, P) 𝓘(ℂ, V) (σ m) B)
    (hπσ : ∀ m, ∀ b ∈ B, π (σ m b) = b) (hσ₀ : ∀ m, σ m b₀ = i (p (.inr m))) {r : ℝ} (hr : 0 < r)
    (hr4 : r ≤ 1 / 4) :
    ∃ (W : Set E) (ρ : E → X), IsOpen W ∧ ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ ρ W ∧
      (∀ x ∈ core (z ∘ Sum.inl) (r / 2), i x ∈ W ∧ ρ (i x) = x) ∧
      (∀ k β, ∀ y ∈ (Γ k).shell β r, y ∈ W ∧
        ρ y = (z (.inl (k, β))).symm ((Γ k).val y β)) ∧
      ∀ m, ∀ᶠ b in 𝓝 b₀, σ m b ∈ W ∧ ρ (σ m b) = p (.inr m) := by
  have hz := H.isCoordinateSystem
  have hp : ∀ s, (z s).symm 0 = p s := fun s => by
    rw [← (hz.1 s).2.2.1, (z s).left_inv (hz.1 s).2.1]
  have hpS : ∀ m, p (.inr m) ∉ range (p ∘ Sum.inl) := by
    rintro m ⟨q, hq⟩
    rw [comp_apply, ← hp, ← hp] at hq
    exact Sum.inl_ne_inr (hz.eq_of_symm_eq (by simp) (by simp) hq).1
  -- the marks are off the charts at the nodes
  let T : ι → Set E := fun k => {y ∈ (Γ k).source | (Γ k).val y ∈ closedBall 0 (1 / 2) ∧
    π y ∈ closedBall b₀ ((Γ k).radius / 2)}
  have hT : ∀ k, IsClosed (T k) := fun k => ((Γ k).isCompact_piece isClosed_closedBall
    (fun u hu => (mem_closedBall_zero_iff.1 hu).trans (by norm_num))
    (half_lt_self (Γ k).radius_pos)).isClosed
  have hmT : ∀ m k, i (p (.inr m)) ∉ T k := by
    rintro m k ⟨h1, h2, h3⟩
    obtain ⟨β, w, hw, -, he⟩ := H.exists_eq_symm h1 (H.range_eq.subset (mem_range_self _))
      ((mem_closedBall_zero_iff.1 h2).trans (by norm_num))
    have h := H.eq_of_eq _ _ he (hpS m)
    rw [← hp] at h
    exact Sum.inr_ne_inl (hz.eq_of_symm_eq (by simp) hw h).1
  have hinj : Injective fun m => i (p (.inr m)) := fun m m' h => by
    have h := H.eq_of_eq _ _ h (hpS m)
    rw [← hp, ← hp] at h
    exact Sum.inr_injective (hz.eq_of_symm_eq (by simp) (by simp) h).1
  obtain ⟨N, hN, hNd⟩ := (finite_range fun m => i (p (.inr m))).t2_separation
  have key := fun m => H.exists_retraction_mark hπ hdim hB hb₀ (hσ m) (hπσ m) (hpS m) (hσ₀ m)
    (N := N (i (p (.inr m))) ∩ ⋂ k, (T k)ᶜ) (((hN _).2.inter
      (isOpen_iInter_of_finite fun k => (hT k).isOpen_compl)).mem_nhds
        ⟨(hN _).1, mem_iInter.2 fun k => hmT m k⟩)
  choose O hON hO g hg hgi δ hδ hδB hδO using key
  -- the charts at the nodes
  let A : Bool → Set (Bool → ℂ) := fun β => {u | u β ≠ 0 ∧ ‖u‖ < 1}
  have hA : ∀ β, IsOpen (A β) := fun β =>
    (isOpen_ne.preimage (continuous_apply β)).inter (isOpen_lt continuous_norm continuous_const)
  let O' : ι × Bool → Set E := fun q => {y ∈ (Γ q.1).source | (Γ q.1).val y ∈ A q.2 ∧ π y ∈ univ}
  have hO' : ∀ q, IsOpen (O' q) := fun q =>
    (Γ q.1).isOpen_piece hπ.continuous (hA q.2) isOpen_univ
  have hnorm : ∀ q : ι × Bool, ∀ y ∈ (Γ q.1).shell q.2 r, ‖(Γ q.1).val y‖ ≤ 1 / 2 := by
    rintro ⟨k, β⟩ y ⟨-, ⟨-, h1, h2⟩, -⟩
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun β' => ?_
    obtain rfl | rfl : β' = β ∨ β' = !β := by cases β <;> cases β' <;> simp
    · exact h1.trans (by linarith)
    · exact h2.trans (by linarith)
  have hKS : core (z ∘ Sum.inl) (r / 2) ⊆ (range (p ∘ Sum.inl))ᶜ := by
    rintro _ hx ⟨q, rfl⟩
    exact hx q ⟨0, mem_ball_self (half_pos hr), hp _⟩
  have hsO : ∀ q : ι × Bool, (Γ q.1).shell q.2 r ⊆ O' q := fun q y hy =>
    ⟨hy.1, ⟨fun h => (half_pos hr).not_ge (by simpa [h] using hy.2.1.1),
      (hnorm q y hy).trans_lt (by norm_num)⟩, mem_univ _⟩
  have hFN : ∀ m, σ m '' closedBall b₀ (δ m) ⊆ O m := fun m =>
    image_subset_iff.2 fun b hb => (hδO m b hb).1
  have hsm : ∀ (q : ι × Bool) m,
      Disjoint ((Γ q.1).shell q.2 r) (σ m '' closedBall b₀ (δ m)) := fun q m =>
    disjoint_left.2 fun y hy hym => mem_iInter.1 (hON m (hFN m hym)).2 q.1
      ⟨hy.1, mem_closedBall_zero_iff.2 (hnorm q y hy), hy.2.2⟩
  obtain ⟨W, ρ, hW, hρ, hρi, hρF⟩ := exists_retraction_prescribed hπ hdim
    (isOpen_compl_branches (p := p)) H.mdifferentiable.mdifferentiableOn
    (fun x hx y _ h => H.eq_of_eq x y h hx) (fun x _ => H.range_eq.subset (mem_range_self x))
    (K := core (z ∘ Sum.inl) (r / 2))
    (isClosed_core fun q => (ball_subset_closedBall.trans (closedBall_subset_closedBall
      (by linarith))).trans (hz.1 (.inl q)).2.2.2).isCompact hKS
    (fun x hx => H.surjective x (hKS hx))
    (F := Sum.elim (fun q : ι × Bool => (Γ q.1).shell q.2 r) fun m => σ m '' closedBall b₀ (δ m))
    (O := Sum.elim O' O)
    (g := Sum.elim (fun (q : ι × Bool) y => (z (.inl q)).symm ((Γ q.1).val y q.2)) g)
    (by
      rintro (q | m)
      · exact ((Γ q.1).isCompact_shell q.2 (by linarith)).isClosed
      · exact ((isCompact_closedBall b₀ (δ m)).image_of_continuousOn
          ((hσ m).continuousOn.mono (hδB m))).isClosed)
    (by
      rintro (⟨k, β⟩ | m) (⟨k', β'⟩ | m') hne
      · by_cases hk : k = k'
        · subst hk
          have hβ : β' = !β := by
            cases β <;> cases β' <;> simp_all
          subst hβ
          refine disjoint_left.2 fun y hy hy' => ?_
          have h1 := hy.2.1.2.2
          have h2 := hy'.2.1.1
          linarith
        · exact (H.disjoint hk).mono (fun y hy => hy.1) fun y hy => hy.1
      · exact hsm (k, β) m'
      · exact (hsm (k', β') m).symm
      · refine (hNd (mem_range_self m) (mem_range_self m') fun h => hne ?_).mono
          ((hFN m).trans ((hON m).trans inter_subset_left))
          ((hFN m').trans ((hON m').trans inter_subset_left))
        exact congrArg Sum.inr (hinj h))
    (by
      rintro (q | m)
      exacts [hsO q, hFN m])
    (by
      rintro (q | m)
      exacts [hO' q, hO m])
    (by
      rintro (q | m)
      · refine contMDiffOn_real_of_mdifferentiableOn (hO' q)
          (((contMDiffOn_symm_of_mem_maximalAtlas (hz.1 (.inl q)).1).mdifferentiableOn
            (by simp)).comp (((Γ q.1).mdifferentiableOn_coord q.2).mono fun y hy => hy.1)
              fun y hy => (hz.1 (.inl q)).2.2.2 (mem_closedBall_zero_iff.2 ?_))
        exact (norm_le_pi_norm ((Γ q.1).val y) q.2).trans hy.2.1.2.le
      · exact hg m)
    (by
      rintro (⟨k, β⟩ | m) x hx hxO
      · obtain ⟨β', w, hw, he, hxe⟩ := H.exists_eq_symm hxO.1
          (H.range_eq.subset (mem_range_self x)) hxO.2.1.2.le
        have hβ : β = β' := by
          by_contra hβ
          exact hxO.2.1.1 (by rw [he, Pi.single_eq_of_ne hβ])
        subst hβ
        change (z (.inl (k, β))).symm ((Γ k).val (i x) β) = x
        rw [he, Pi.single_eq_same]
        exact (H.eq_of_eq _ _ hxe (hKS hx)).symm
      · exact hgi m x (hKS hx) hxO)
  refine ⟨W, ρ, hW, hρ, hρi, fun k β y hy => hρF (.inl (k, β)) y hy, fun m => ?_⟩
  filter_upwards [closedBall_mem_nhds b₀ (hδ m)] with b hb
  obtain ⟨h1, h2⟩ := hρF (.inr m) _ (mem_image_of_mem _ hb)
  exact ⟨h1, h2.trans (hδO m b hb).2⟩

end IsCentralFibre

end StableMappingClass.Moduli
