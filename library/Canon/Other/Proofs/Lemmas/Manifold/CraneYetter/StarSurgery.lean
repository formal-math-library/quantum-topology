import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.StarRegions

/-!
# The map of a pictured space to the result of surgery

A map of the sphere less cones and cut strands onto the exterior of the tubes and the new tori of
the meridians, identifying reflected points of cones, turns the pictures of the regions into one
injective map of their union less the caps. On the boundary of each solid torus it keeps the
meridional angle, which is the first angle of the new torus, so it extends over the solid tori.

## Main results

* `Canon.CraneYetter.ArchSystem.exists_strand_of_notMem_cutImage`
* `Canon.CraneYetter.StarPicture.exists_regionMap`, `exists_torusMap`
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.CraneYetter

open Link Link.IsOpenTubeFamily

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {L : Link} {κ : Type} (A : ArchSystem L κ)
  {N : Type} [TopologicalSpace N] [ChartedSpace E N] [IsManifold (𝓡 3) ∞ N]
  {o : ManifoldOrientation (𝓡 3) N} {ψ : SphereThree → N}
  {σ : Fin L.numComponents → ℝ × ℂ → N}

namespace ArchSystem

/-- What the cut map reaches: the exterior of the tubes and the new tori of the meridians. -/
def cutImage (ψ : SphereThree → N) (σ : Fin L.numComponents → ℝ × ℂ → N) : Set N :=
  ψ '' (⋃ i, sphereTube A.tube i '' {p | ‖p.2‖ < 1})ᶜ ∪
    ⋃ t, onSolidTorus (σ (A.ring t)) '' {p | ‖p.2‖ ≤ 1}

variable {A}

/-- The inside of the new torus of a strand is not reached by the cut map. -/
theorem notMem_cutImage (g : L.IsSurgeryGluing o A.tube ψ σ) {j : Fin L.numComponents}
    (hj : j ∉ range A.ring) {a : Circle} {w : ℂ} (hw : ‖w‖ < 1) :
    onSolidTorus (σ j) (a, w) ∉ A.cutImage ψ σ := by
  rintro (⟨q, hq, e⟩ | h)
  · have hq' : q ∉ L.sphereImage := fun h' => by
      obtain ⟨i, b, rfl⟩ := g.tubes.mem_sphereImage_iff.1 h'
      exact hq (mem_iUnion.2 ⟨i, (b, 0), by simp, rfl⟩)
    rcases eq_or_ne w 0 with rfl | hw0
    · exact g.core_notMem j _ ⟨q, hq', e⟩
    obtain ⟨r, b, hr, rfl⟩ := Link.IsSurgeryGluing.exists_polar hw0
    rw [g.onSolidTorus_eq j a b hr] at e
    refine hq (mem_iUnion.2 ⟨j, (b, (r : ℂ) * a), ?_, (g.exterior_injective hq'
      (g.tubes.sphereTube_notMem (by simp [hr.ne', Circle.coe_ne_zero])) e).symm⟩)
    simpa [abs_of_pos hr, Circle.norm_coe] using hw
  · obtain ⟨t, ⟨a', w'⟩, -, e⟩ := mem_iUnion.1 h
    exact hj ⟨t, (g.onSolidTorus_injective e).1⟩

/-- What the cut map does not reach lies inside the new torus of a strand. -/
theorem exists_strand_of_notMem_cutImage (g : L.IsSurgeryGluing o A.tube ψ σ) {n : N}
    (hn : n ∉ A.cutImage ψ σ) :
    ∃ j ∉ range A.ring, ∃ p : Circle × ℂ, ‖p.2‖ < 1 ∧ onSolidTorus (σ j) p = n := by
  have key : ∀ i (p : Circle × ℂ), ‖p.2‖ < 1 → onSolidTorus (σ i) p = n →
      ∃ j ∉ range A.ring, ∃ p : Circle × ℂ, ‖p.2‖ < 1 ∧ onSolidTorus (σ j) p = n :=
    fun i p hp e => ⟨i, fun ⟨t, ht⟩ => hn (.inr (mem_iUnion.2 ⟨t, p, hp.le, ht ▸ e⟩)), p, hp, e⟩
  rcases g.cover n with ⟨q, hq, rfl⟩ | ⟨i, t, rfl⟩
  · by_cases h : q ∈ ⋃ i, sphereTube A.tube i '' {p | ‖p.2‖ < 1}
    · obtain ⟨i, ⟨b, z⟩, hz, rfl⟩ := mem_iUnion.1 h
      have hz0 : z ≠ 0 := fun h0 =>
        hq (g.tubes.mem_sphereImage_iff.2 ⟨i, b, by subst h0; rfl⟩)
      obtain ⟨r, a, hr, rfl⟩ := Link.IsSurgeryGluing.exists_polar hz0
      exact key i (a, (r : ℂ) * b) (by simpa [abs_of_pos hr, Circle.norm_coe] using hz)
        (g.onSolidTorus_eq i a b hr)
    · exact absurd (.inl ⟨q, h, rfl⟩) hn
  · exact key i (tubeCover (t, 0)) (by simp [tubeCover])
      (onSolidTorus_tubeCover (g.solid_periodic i) (t, 0))

/-- A boundary point of the cone on one side is met by the reflection from the other. -/
theorem archReflection_mem {b : Bool} {x : ℂ × ℝ} (hx : x ∈ coneBoundaryModel b) :
    archReflection x ∈ coneBoundaryModel (!b) := by
  cases b <;> simpa [coneBoundaryModel, archReflection, sideSign] using hx

/-- A boundary point of a cone lies in the window. -/
theorem coneBoundaryModel_subset {b : Bool} {x : ℂ × ℝ} (hx : x ∈ coneBoundaryModel b) :
    x ∈ archWindow := by
  obtain ⟨h1, h2, -⟩ := hx
  have h0 := norm_nonneg x.1
  refine ⟨by linarith, abs_le.2 ?_⟩
  cases b <;> simp [sideSign] at h1 h2 <;> constructor <;> linarith

/-- The arches are injective on windows. -/
theorem archMap_inj {t t' : κ} {x x' : ℂ × ℝ} {b b' : Bool} (hx : x ∈ coneBoundaryModel b)
    (hx' : x' ∈ coneBoundaryModel b') (e : A.archMap t x = A.archMap t' x') :
    t = t' ∧ x = x' :=
  A.injOn_arch t t' x (coneBoundaryModel_subset hx) x' (coneBoundaryModel_subset hx')
    (toSphereThree_injective e)

end ArchSystem

/-- A map of the sphere less cones and cut strands as the cut map of surgery has it. -/
structure IsCutMap (χ : SphereThree → N) (ψ : SphereThree → N)
    (σ : Fin L.numComponents → ℝ × ℂ → N) : Prop where
  continuousOn : ContinuousOn χ A.cutExterior
  image_eq : χ '' A.cutExterior = A.cutImage ψ σ
  eq_iff : ∀ q ∈ A.cutExterior, ∀ q' ∈ A.cutExterior, χ q = χ q' ↔ q = q' ∨
    ∃ t b, ∃ x ∈ coneBoundaryModel b, q = A.archMap t x ∧
      q' = A.archMap t (archReflection x)
  angle : ∀ j ∉ range A.ring, ∀ q ∈ A.cutExterior, ∀ b a : Circle,
    q = sphereTube A.tube j (b, (a : ℂ)) → q ∉ A.middle →
      ∃ b' : Circle, χ q = ψ (sphereTube A.tube j (b', (a : ℂ)))

namespace StarPicture

variable {ι τ Y : Type} [TopologicalSpace Y] {A} (P : StarPicture A ι τ Y) {χ : SphereThree → N}

/-- The regions less the open caps. -/
def body (i : ι) : Set Y := P.region i ∩ P.picture i ⁻¹' (P.outer i '' ball 0 1)ᶜ

omit [ChartedSpace E N] [IsManifold (𝓡 3) ∞ N] in
/-- The pictures of one point of two regions have one image under the cut map. -/
theorem cutMap_picture_eq (hχ : IsCutMap A χ ψ σ) {i j : ι} {y : Y} (hi : y ∈ P.region i)
    (hj : y ∈ P.region j) : χ (P.picture i y) = χ (P.picture j y) := by
  rcases eq_or_ne i j with rfl | hne
  · rfl
  obtain ⟨t, hface, hsub⟩ := P.mem_face_of_mem_inter i j hne y ⟨hi, hj⟩
  obtain ⟨b, rfl⟩ := hsub (mem_insert i {j})
  obtain ⟨b', rfl⟩ := hsub (mem_insert_of_mem _ (mem_singleton j))
  obtain ⟨x, hx, e1, e2⟩ := P.face_match t y hface
  have hmem : ∀ c, y ∈ P.region (P.side t c) →
      P.picture (P.side t c) y ∈ A.cutExterior := fun c hc =>
    P.mem_cutExterior hc (P.cone_subset t c (.inr ((P.mem_face_iff t c y hc).1 hface)))
  have key : χ (P.picture (P.side t true) y) = χ (P.picture (P.side t false) y) :=
    (hχ.eq_iff _ (hmem true (P.face_subset t true hface)) _
      (hmem false (P.face_subset t false hface))).2 (.inr ⟨t, true, x, hx, e1, e2⟩)
  cases b <;> cases b' <;> first | rfl | exact key | exact key.symm

/-- The picture of a point of a body is in the cut exterior. -/
theorem picture_mem_of_mem_body {i : ι} {y : Y} (h : y ∈ P.body i) :
    P.picture i y ∈ A.cutExterior :=
  P.mem_cutExterior h.1 (P.mem_star_of_notMem_outer h.2)

variable [T2Space Y] [Finite ι] [Nonempty N]

omit [ChartedSpace E N] [IsManifold (𝓡 3) ∞ N] in
/-- The pictures followed by the cut map are one injective continuous map of the bodies. -/
theorem exists_regionMap (hχ : IsCutMap A χ ψ σ) :
    ∃ F : Y → N, ContinuousOn F (⋃ i, P.body i) ∧ InjOn F (⋃ i, P.body i) ∧
      ∀ i, ∀ y ∈ P.region i, F y = χ (P.picture i y) := by
  classical
  let F : Y → N := fun y => if h : ∃ i, y ∈ P.region i then χ (P.picture h.choose y)
    else Classical.arbitrary N
  have hF : ∀ i, ∀ y ∈ P.region i, F y = χ (P.picture i y) := fun i y hy => by
    have h : ∃ i, y ∈ P.region i := ⟨i, hy⟩
    simp only [F, dif_pos h]
    exact P.cutMap_picture_eq hχ h.choose_spec hy
  refine ⟨F, ?_, ?_, hF⟩
  · refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _) (fun i => ?_) fun i => ?_
    · exact (P.continuousOn_picture i).preimage_isClosed_of_isClosed (P.isCompact_region i).isClosed
        ((P.isOpenEmbedding_outer i).isOpenMap _ isOpen_ball).isClosed_compl
    · refine ContinuousOn.congr (hχ.continuousOn.comp ((P.continuousOn_picture i).mono
        inter_subset_left) fun y hy => P.picture_mem_of_mem_body hy) fun y hy => hF i y hy.1
  · intro y hy y' hy' e
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy'
    rw [hF i y hi.1, hF j y' hj.1, hχ.eq_iff _ (P.picture_mem_of_mem_body hi) _
      (P.picture_mem_of_mem_body hj)] at e
    rcases e with e | ⟨t, b, x, hx, e1, e2⟩
    · obtain rfl : i = j := by_contra fun hne => disjoint_left.1 (P.disjoint_star hne)
        (P.mem_star_of_notMem_outer hi.2) (e ▸ P.mem_star_of_notMem_outer hj.2)
      exact P.injOn_picture i hi.1 hj.1 e
    · have hc : P.picture i y ∈ A.coneBoundary t b := e1 ▸ mem_image_of_mem _ hx
      have hc' : P.picture j y' ∈ A.coneBoundary t (!b) :=
        e2 ▸ mem_image_of_mem _ (ArchSystem.archReflection_mem hx)
      obtain rfl : i = P.side t b := by_contra fun hne => disjoint_left.1 (P.disjoint_star hne)
        (P.mem_star_of_notMem_outer hi.2) (P.cone_subset t b (.inr hc))
      obtain rfl : j = P.side t (!b) := by_contra fun hne => disjoint_left.1 (P.disjoint_star hne)
        (P.mem_star_of_notMem_outer hj.2) (P.cone_subset t (!b) (.inr hc'))
      have hf := (P.mem_face_iff t b y hi.1).2 hc
      obtain ⟨x₀, hx₀, f1, f2⟩ := P.face_match t y hf
      refine P.injOn_picture (P.side t (!b)) (P.face_subset t _ hf) hj.1 ?_
      cases b with
      | true =>
        obtain ⟨-, rfl⟩ := ArchSystem.archMap_inj hx₀ hx (f1.symm.trans e1)
        exact f2.trans e2.symm
      | false =>
        obtain ⟨-, h⟩ := ArchSystem.archMap_inj (ArchSystem.archReflection_mem hx₀) hx
          (f2.symm.trans e1)
        refine f1.trans ?_
        rw [e2, ← h]
        simp [archReflection]

omit [T2Space Y] [Finite ι] [Nonempty N] in
/-- A point of a solid torus in a region is in its body, and the cut map keeps its angle. -/
theorem exists_angle (g : L.IsSurgeryGluing o A.tube ψ σ) (hχ : IsCutMap A χ ψ σ) {i : ι} {Δ : τ}
    {a b : Circle} (h : P.torus Δ (a, b) ∈ P.region i) :
    P.torus Δ (a, b) ∈ P.body i ∧ ∃ b' : Circle,
      χ (P.picture i (P.torus Δ (a, b))) = onSolidTorus (σ (P.strand Δ)) (a, (b' : ℂ)) := by
  obtain ⟨-, hout, hmid, c, hc⟩ := P.picture_torus i Δ (a, b) (by simp [Circle.norm_coe]) h
  have hb : P.torus Δ (a, b) ∈ P.body i := ⟨h, fun h' => hout (image_subset_range _ _ h')⟩
  have hj : P.strand Δ ∉ range A.ring := by
    rw [← mem_compl_iff, ← P.range_strand]
    exact mem_range_self Δ
  obtain ⟨b', hb'⟩ := hχ.angle _ hj _ (P.picture_mem_of_mem_body hb) c a hc hmid
  refine ⟨hb, b', hb'.trans ?_⟩
  simpa using (g.onSolidTorus_eq (P.strand Δ) a b' one_pos).symm

variable [T2Space N]

omit [T2Space Y] [Finite ι] [Nonempty N] in
/-- The region map on the boundary of a solid torus extends to a homeomorphism onto the new torus
of its strand. -/
theorem exists_torusMap (g : L.IsSurgeryGluing o A.tube ψ σ) (hχ : IsCutMap A χ ψ σ) {F : Y → N}
    (hFc : ContinuousOn F (⋃ i, P.body i)) (hFi : InjOn F (⋃ i, P.body i))
    (hF : ∀ i, ∀ y ∈ P.region i, F y = χ (P.picture i y)) (Δ : τ) :
    ∃ T : Circle × ℂ → N, ContinuousOn T solidSet ∧ InjOn T solidSet ∧
      (∀ p, ‖p.2‖ = 1 → T p = F (P.torus Δ p)) ∧
      (∀ p, ‖p.2‖ < 1 → T p ∉ A.cutImage ψ σ) ∧
      (∀ p ∈ solidSet, ∃ p' ∈ solidSet, T p = onSolidTorus (σ (P.strand Δ)) p') ∧
      ∀ p ∈ solidSet, ∃ p' ∈ solidSet, T p' = onSolidTorus (σ (P.strand Δ)) p := by
  set j := P.strand Δ
  have hj : j ∉ range A.ring := by
    rw [← mem_compl_iff, ← P.range_strand]
    exact mem_range_self Δ
  have hσ : Continuous (onSolidTorus (σ j)) := continuous_onSolidTorus (g.solid_periodic j)
    (continuous_iff_continuousAt.2 fun p =>
      (g.solid_localDiffeomorph j p).contMDiffAt.continuousAt)
  let ρ : Circle × Circle → Circle × ℂ := fun p => (p.1, (p.2 : ℂ))
  have hex : ∀ p : Circle × Circle, P.torus Δ (ρ p) ∈ ⋃ i, P.body i ∧
      ∃ b' : Circle, F (P.torus Δ (ρ p)) = onSolidTorus (σ j) (p.1, (b' : ℂ)) := fun ⟨a, b⟩ => by
    obtain ⟨i, hi⟩ := P.exists_region Δ (a, (b : ℂ)) (Circle.norm_coe b)
    obtain ⟨hb, b', hb'⟩ := P.exists_angle g hχ hi
    exact ⟨mem_iUnion.2 ⟨i, hb⟩, b', (hF i _ hi).trans hb'⟩
  choose hbody G hG using hex
  have he : IsClosedEmbedding (onSolidTorus (σ j) ∘ ρ) :=
    (hσ.comp (by fun_prop)).isClosedEmbedding fun p q e => by
      obtain ⟨-, ha, hz⟩ := g.onSolidTorus_injective e
      exact Prod.ext ha (Circle.ext hz)
  have hGc : Continuous G := by
    refine continuous_snd.comp (?_ : Continuous fun p : Circle × Circle => (p.1, G p))
    rw [he.isEmbedding.continuous_iff]
    have : Continuous fun p => F (P.torus Δ (ρ p)) :=
      hFc.comp_continuous ((P.continuousOn_torus Δ).comp_continuous (by fun_prop)
        fun p => show ‖(p.2 : ℂ)‖ ≤ 1 from (Circle.norm_coe _).le) hbody
    exact this.congr fun p => hG p
  have hGi : ∀ a, Injective fun b => G (a, b) := fun a b b' e => by
    have h : F (P.torus Δ (ρ (a, b))) = F (P.torus Δ (ρ (a, b'))) := by
      rw [hG, hG]
      exact congrArg (fun c : Circle => onSolidTorus (σ j) (a, (c : ℂ))) e
    have := (P.torus_eq_imp Δ Δ (ρ (a, b)) (Circle.norm_coe b).le (ρ (a, b'))
      (Circle.norm_coe b').le (hFi (hbody _) (hbody _) h)).2
    exact Circle.ext (congrArg Prod.snd this)
  obtain ⟨H, hHc, hHb, hHn, -, hH⟩ := exists_solidTorusExtension hGc hGi
  refine ⟨onSolidTorus (σ j) ∘ H, hσ.comp_continuousOn hHc, fun p hp q hq e => ?_,
    fun p hp => ?_, fun p hp => ?_, fun p hp => ⟨H p, hHb.mapsTo hp, rfl⟩, fun p hp => ?_⟩
  · obtain ⟨-, ha, hz⟩ := g.onSolidTorus_injective e
    exact hHb.injOn hp hq (Prod.ext ha hz)
  · obtain ⟨a, z⟩ := p
    obtain ⟨b, rfl⟩ : ∃ b : Circle, (b : ℂ) = z :=
      ⟨Circle.exp z.arg, by simpa [show ‖z‖ = 1 from hp] using norm_mul_exp_arg z⟩
    rw [comp_apply, hH]
    exact (hG (a, b)).symm
  · exact A.notMem_cutImage g hj (by rwa [hHn])
  · obtain ⟨p', hp', rfl⟩ := hHb.surjOn hp
    exact ⟨p', hp', rfl⟩

end StarPicture

end Canon.CraneYetter

end
