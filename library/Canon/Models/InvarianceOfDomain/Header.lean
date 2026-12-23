import Canon.Models.ConvexUnionLocalHomology
import Canon.Models.LocalHomologyLimit
import Canon.Models.LocalHomologyTransport
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Topology.Connected.LocallyPathConnected

noncomputable section

open Set Metric LocalHomologyPairs

namespace InvarianceOfDomain

section Defs

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def IsCell (k : ℕ) (K : Set E) : Prop :=
  ∃ h : (Fin k → ℝ) → E, ContinuousOn h (Icc 0 1) ∧ InjOn h (Icc 0 1) ∧ h '' Icc 0 1 = K

def IsSphere (k : ℕ) (K : Set E) : Prop :=
  ∃ h : EuclideanSpace ℝ (Fin (k + 1)) → E, ContinuousOn h (sphere 0 1) ∧
    InjOn h (sphere 0 1) ∧ h '' sphere 0 1 = K

def IsPointlike (K : Set E) : Prop :=
  ∀ x (hx : x ∈ K) (i : ℕ), Function.Bijective (restrict ℤ (singleton_subset_iff.2 hx) i)

omit [NormedSpace ℝ E] in
theorem IsCell.image {k : ℕ} {K : Set E} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hK : IsCell k K) {f : E → F} (hf : ContinuousOn f K) (hi : InjOn f K) : IsCell k (f '' K) := by
  obtain ⟨h, hc, hinj, rfl⟩ := hK
  exact ⟨f ∘ h, hf.comp hc (mapsTo_image h _), hi.comp hinj (mapsTo_image h _), image_comp f h _⟩

omit [NormedSpace ℝ E] in
theorem IsSphere.image {k : ℕ} {K : Set E} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hK : IsSphere k K) {f : E → F} (hf : ContinuousOn f K) (hi : InjOn f K) :
    IsSphere k (f '' K) := by
  obtain ⟨h, hc, hinj, rfl⟩ := hK
  exact ⟨f ∘ h, hf.comp hc (mapsTo_image h _), hi.comp hinj (mapsTo_image h _), image_comp f h _⟩

end Defs

def CellsPointlike : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) (K : Set E),
    IsCell k K → IsPointlike K

def SphereLH : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) (K : Set E),
    k < Module.finrank ℝ E → IsSphere k K → ∀ x (hx : x ∈ K) (i : ℕ),
      (i + k = Module.finrank ℝ E →
        Nonempty (LinearMap.ker (restrict ℤ (singleton_subset_iff.2 hx) i) ≃+ ℤ)) ∧
      (i + k ≠ Module.finrank ℝ E →
        Subsingleton (LinearMap.ker (restrict ℤ (singleton_subset_iff.2 hx) i)))

def H0Bridge : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E),
    (IsClosed K → (∀ α : LH ℤ E K 1, α = 0) → Kᶜ.Nonempty → IsPathConnected Kᶜ) ∧
      (IsPathConnected Kᶜ → ∀ α : LH ℤ E K 1, α = 0)

def Shapes : Prop :=
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ),
    Module.finrank ℝ E = k + 1 → ∀ (x : E) (r : ℝ), 0 < r →
      IsCell (k + 1) (closedBall x r) ∧ IsSphere k (sphere x r)) ∧
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (K : Set E), IsSphere (k + 1) K →
    ∃ A B S : Set E, IsCell (k + 1) A ∧ IsCell (k + 1) B ∧ IsSphere k S ∧ A ∪ B = K ∧ A ∩ B = S) ∧
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E), IsSphere 0 K →
    ∃ p q : E, p ≠ q ∧ K = {p, q})

def InvarianceOfDomainIn (n : ℕ) : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
    Module.finrank ℝ E = n → Module.finrank ℝ F = n →
    ∀ (U : Set E) (f : E → F), IsOpen U → ContinuousOn f U → InjOn f U → IsOpen (f '' U)

def InvarianceOfDomainLow : Prop := InvarianceOfDomainIn 0 ∧ InvarianceOfDomainIn 1

def InvarianceOfDimension : Prop :=
  ∀ (m n : ℕ) (U : Set (EuclideanSpace ℝ (Fin m))) (V : Set (EuclideanSpace ℝ (Fin n))),
    IsOpen U → IsOpen V → U.Nonempty → Nonempty (U ≃ₜ V) → m = n

def OpenMapManifold (n : ℕ) : Prop :=
  ∀ (M N : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] (f : M → N),
    Continuous f → Function.Injective f → IsOpenMap f

def BoxSeparates (n : ℕ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    Module.finrank ℝ E = n + 1 → ∀ κ : (Fin (n + 1) → ℝ) → E,
      ContinuousOn κ (closedBall 0 1) → InjOn κ (closedBall 0 1) →
      let W := κ '' ball 0 1
      let Wp := κ '' (ball 0 1 ∩ {u | 0 < u 0})
      let Wm := κ '' (ball 0 1 ∩ {u | u 0 < 0})
      IsOpen W ∧ IsOpen Wp ∧ IsOpen Wm ∧ IsPathConnected Wp ∧ IsPathConnected Wm ∧
        Disjoint Wp Wm ∧ W \ κ '' (ball 0 1 ∩ {u | u 0 = 0}) = Wp ∪ Wm

def HalfSpaceInterior (n : ℕ) : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
    Module.finrank ℝ E = n → Module.finrank ℝ F = n →
    ∀ (ℓ : E →L[ℝ] ℝ) (μ : F →L[ℝ] ℝ) (U : Set E) (f : E → F), ℓ ≠ 0 → μ ≠ 0 → IsOpen U →
      ContinuousOn f (U ∩ {x | 0 ≤ ℓ x}) → InjOn f (U ∩ {x | 0 ≤ ℓ x}) →
      MapsTo f (U ∩ {x | 0 ≤ ℓ x}) {y | 0 ≤ μ y} →
      (∀ x ∈ U, 0 < ℓ x → 0 < μ (f x)) ∧
      (MapsTo f (U ∩ {x | ℓ x = 0}) {y | μ y = 0} →
        ∃ V : Set F, IsOpen V ∧ f '' (U ∩ {x | 0 ≤ ℓ x}) = V ∩ {y | 0 ≤ μ y})

def LocalDegree (n : ℕ) : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
    Module.finrank ℝ E = n → Module.finrank ℝ F = n →
    ∀ (U : Set E) (f : C(U, F)), IsOpen U → ∀ (hf : Function.Injective f) (x : U) (i : ℕ),
      Function.Bijective (LocalHomologyTransport.lhMap ℤ f
        (K := {x}) (L := {f x}) (fun _ hy => hf hy) i)

theorem exists_ne_zero_of_sphereLH (hB : SphereLH) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} (hE : Module.finrank ℝ E = m + 2)
    {K : Set E} (hK : IsSphere (m + 1) K) (hne : K.Nonempty) : ∃ α : LH ℤ E K 1, α ≠ 0 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨e⟩ := (hB E (m + 1) K (by omega) hK x hx 1).1 (by omega)
  refine ⟨(e.symm 1 : LinearMap.ker _), fun h => ?_⟩
  have h1 : e.symm 1 = 0 := Subtype.ext h
  simpa only [AddEquiv.apply_symm_apply, map_zero, one_ne_zero] using congrArg e h1

theorem isOpen_image_ball (hA : CellsPointlike) (hB : SphereLH) (hC : H0Bridge) (hD : Shapes)
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {m : ℕ}
    (hE : Module.finrank ℝ E = m + 2) (hF : Module.finrank ℝ F = m + 2) {f : E → F} {x : E}
    {r : ℝ} (hr : 0 < r) (hc : ContinuousOn f (closedBall x r)) (hi : InjOn f (closedBall x r)) :
    IsOpen (f '' ball x r) := by
  set D := f '' closedBall x r
  set S := f '' sphere x r
  set P := f '' ball x r
  have hEn : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hFn : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨hcell, hsph⟩ := hD.1 E (m + 1) hE x r hr
  have hDc : IsCell (m + 1 + 1) D := hcell.image hc hi
  have hSs : IsSphere (m + 1) S :=
    hsph.image (hc.mono sphere_subset_closedBall) (hi.mono sphere_subset_closedBall)
  have hDcpt : IsCompact D := (isCompact_closedBall x r).image_of_continuousOn hc
  have hScpt : IsCompact S :=
    (isCompact_sphere x r).image_of_continuousOn (hc.mono sphere_subset_closedBall)
  have hDne : D.Nonempty := ⟨f x, mem_image_of_mem f (mem_closedBall_self hr.le)⟩
  have hLD : ∀ α : LH ℤ F D 1, α = 0 := by
    obtain ⟨z, hz⟩ := hDne
    have hsub := ConvexUnionLocalHomology.subsingleton_LH_at ℤ hF (k := 1) (by omega) z
    intro α
    exact (hA F _ D hDc z hz 1).1 (Subsingleton.elim _ _)
  have hDcne : Dᶜ.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    exact noncompact_univ F (h ▸ hDcpt)
  have hQ : IsPathConnected Dᶜ := (hC F D).1 hDcpt.isClosed hLD hDcne
  have hSne : S.Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine ⟨f (x + (r / ‖v‖) • v), mem_image_of_mem f ?_⟩
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hr (norm_pos_iff.2 hv)), div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]
  obtain ⟨α, hα⟩ := exists_ne_zero_of_sphereLH hB hF hSs hSne
  have hSnot : ¬ IsPathConnected Sᶜ := fun h => hα ((hC F S).2 h α)
  have hDPS : D = P ∪ S := by
    show f '' closedBall x r = f '' ball x r ∪ f '' sphere x r
    rw [← image_union, ball_union_sphere]
  have hPS : Disjoint P S := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have := hi (sphere_subset_closedBall hb) (ball_subset_closedBall ha) hab
    subst this
    exact (ne_of_lt (mem_ball.1 ha)) (mem_sphere.1 hb)
  have hSc : Sᶜ = P ∪ Dᶜ := by
    ext y
    constructor
    · intro hy
      by_cases hyD : y ∈ D
      · rw [hDPS] at hyD
        exact Or.inl (hyD.resolve_right hy)
      · exact Or.inr hyD
    · rintro (hy | hy) hyS
      · exact Set.disjoint_left.1 hPS hy hyS
      · exact hy (hDPS ▸ Or.inr hyS)
  have hPc : IsPathConnected P := by
    refine (convex_ball x r).isPathConnected ⟨x, mem_ball_self hr⟩ |>.image' ?_
    exact hc.mono ball_subset_closedBall
  have hSo : IsOpen Sᶜ := hScpt.isClosed.isOpen_compl
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have hyS : y ∈ Sᶜ := hSc ▸ Or.inl hy
  refine Filter.mem_of_superset ((hSo.pathComponentIn y).mem_nhds (mem_pathComponentIn_self hyS)) ?_
  intro z hz
  by_contra hzP
  have hzD : z ∈ Dᶜ := ((hSc ▸ pathComponentIn_subset hz : z ∈ P ∪ Dᶜ)).resolve_left hzP
  apply hSnot
  have h1 : P ⊆ pathComponentIn Sᶜ y := hPc.subset_pathComponentIn hy (hSc ▸ subset_union_left)
  have h2 : Dᶜ ⊆ pathComponentIn Sᶜ y := by
    rw [← pathComponentIn_congr hz]
    exact hQ.subset_pathComponentIn hzD (hSc ▸ subset_union_right)
  have : Sᶜ = pathComponentIn Sᶜ y :=
    Subset.antisymm (fun w hw => (hSc ▸ hw : w ∈ P ∪ Dᶜ).elim (fun h => h1 h) (fun h => h2 h))
      pathComponentIn_subset
  rw [this]
  exact isPathConnected_pathComponentIn hyS

theorem invarianceOfDomain_of_parts (hA : CellsPointlike) (hB : SphereLH) (hC : H0Bridge)
    (hD : Shapes) (m : ℕ) : InvarianceOfDomainIn (m + 2) := by
  intro E F _ _ _ _ _ _ hE hF U f hU hc hi
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  have hO := isOpen_image_ball hA hB hC hD hE hF hr (hc.mono hrU) (hi.mono hrU)
  exact Filter.mem_of_superset (hO.mem_nhds (mem_image_of_mem f (mem_ball_self hr)))
    (image_mono (ball_subset_closedBall.trans hrU))

theorem invarianceOfDomain_of_parts_all (hA : CellsPointlike) (hB : SphereLH) (hC : H0Bridge)
    (hD : Shapes) (hL : InvarianceOfDomainLow) (n : ℕ) : InvarianceOfDomainIn n := by
  match n with
  | 0 => exact hL.1
  | 1 => exact hL.2
  | m + 2 => exact invarianceOfDomain_of_parts hA hB hC hD m

end InvarianceOfDomain
