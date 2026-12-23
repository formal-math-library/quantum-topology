/-
Pushing pieces of the pants times the circle along rays of plane coordinates.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Manifold3.SeifertBlocks.EulerNumber
import Canon.Lemmas.Manifold3.SeifertBlocks.Fibration
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.GraphShift
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.Euler

/-!
# Pushes along rays in the pants

A compact piece of the pants times the circle which, in a coordinate of the plane, meets every ray
over every angle of the fibre at most once is carried by an isotopy of the manifold to a fixed
distance along the rays.

## Main results

* `Manifold3.SeifertBlocks.isOpenEmbedding_pants`: the pants times the circle.
* `Manifold3.SeifertBlocks.exists_isotopic_ray_push`
-/

open Set Function Filter Topology Complex
open scoped Manifold ContDiff
open Jordan (dir)

noncomputable section

namespace Manifold3.SeifertBlocks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b)

/-- The pants times the circle are openly embedded. -/
theorem isOpenEmbedding_pants :
    IsOpenEmbedding fun x : Circle × domain => B.pants (arg (x.1 : ℂ), (x.2 : ℂ)) := by
  have hc : Continuous fun q : ℝ × domain => B.pants (q.1, (q.2 : ℂ)) :=
    continuous_iff_continuousAt.2 fun q => (B.continuousAt_pants (x := (q.1, (q.2 : ℂ))) q.2.2).comp
      (f := fun q : ℝ × domain => (q.1, (q.2 : ℂ))) (by fun_prop)
  have hper : ∀ φ φ' : ℝ, ∀ z : domain, Circle.exp φ = Circle.exp φ' →
      B.pants (φ, (z : ℂ)) = B.pants (φ', (z : ℂ)) := fun φ φ' z h =>
    (B.pants_eq_iff _ _ _ _ z.2 z.2).2 ⟨rfl, by
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
      exact ⟨k, by rw [hk]; ring⟩⟩
  refine .of_continuous_injective_isOpenMap (continuous_periodic_comp_arg hc hper) ?_ ?_
  · rintro ⟨c, z⟩ ⟨c', z'⟩ h
    obtain ⟨hz, k, hk⟩ := (B.pants_eq_iff _ _ _ _ z.2 z'.2).1 h
    refine Prod.ext ?_ (Subtype.ext hz)
    show c = c'
    rw [← Circle.exp_arg c, ← Circle.exp_arg c']
    exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩
  · refine IsOpenMap.of_comp (f := Prod.map Circle.exp id)
      (Circle.exp.continuous.prodMap continuous_id)
      (Circle.exp_surjective.prodMap surjective_id) ?_
    intro V hV
    have hj : IsOpenEmbedding fun y : ℝ × domain => (y.1, (y.2 : ℂ)) :=
      IsOpenEmbedding.id.prodMap isOpen_domain.isOpenEmbedding_subtypeVal
    have h : (fun x : Circle × domain => B.pants (arg (x.1 : ℂ), (x.2 : ℂ))) ∘
        Prod.map Circle.exp id '' V = B.pants '' ((fun y : ℝ × domain => (y.1, (y.2 : ℂ))) '' V) := by
      rw [image_image]
      exact image_congr fun y _ => B.pants_arg_exp y.1 y.2.2
    rw [h]
    refine isOpen_image_of_periodic B.contMDiffOn_pants.continuousOn
      (fun x hx y hy h => ((B.pants_eq_iff x.1 y.1 x.2 y.2 hx.2 hy.2).1 h)) (hj.isOpenMap V hV) ?_
    rintro _ ⟨v, -, rfl⟩
    exact ⟨mem_univ _, v.2.2⟩

variable [T2Space M]

/-- **Pushes along rays.** Let `g` map an open set `V` of the plane, off `0`, injectively into the
pants, let `K` be a compact set of pairs of an angle and a point of `V`, at most one on each ray,
and let the part of each such ray up to the distance `τ` lie in `V`. An isotopy carries the points
of `g` over `K` to the distance `τ` along their rays. -/
theorem exists_isotopic_ray_push {V : Set ℂ} (hV : IsOpen V) (h0 : (0 : ℂ) ∉ V) {g : ℂ → ℂ}
    (hg : ContinuousOn g V) (hgi : InjOn g V) (hgd : MapsTo g V domain) {K : Set (Circle × ℂ)}
    (hK : IsCompact K) (hKV : ∀ x ∈ K, x.2 ∈ V) (hinj : InjOn (fun x => (x.1, dir x.2)) K)
    {τ : ℝ} (hray : ∀ x ∈ K, ∀ ρ ∈ uIcc ‖x.2‖ τ, (ρ : ℂ) * dir x.2 ∈ V) :
    ∃ h : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ h 1 ∧ ∀ x ∈ K,
      h (B.pants (arg (x.1 : ℂ), g x.2)) =
        B.pants (arg (x.1 : ℂ), g ((τ : ℂ) * dir x.2)) := by
  -- the polar coordinates
  let Ω : Set ((Circle × Circle) × ℝ) := {y | 0 < y.2 ∧ (y.2 : ℂ) * (y.1.2 : ℂ) ∈ V}
  have hΩ : IsOpen Ω := (isOpen_lt continuous_const continuous_snd).inter
    (hV.preimage (by fun_prop))
  have hgV : IsOpenEmbedding fun w : V => (⟨g w, hgd w.2⟩ : domain) := by
    refine .of_continuous_injective_isOpenMap (hg.domRestrict.subtype_mk _) ?_ ?_
    · exact fun v w h => Subtype.ext (hgi v.2 w.2 (congrArg Subtype.val h))
    · intro U hU
      obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hU
      refine isOpen_induced_iff.2 ⟨g '' (V ∩ O), Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl
        (hV.inter hO) (hg.mono inter_subset_left) (hgi.mono inter_subset_left), ?_⟩
      ext z
      constructor
      · rintro ⟨w, ⟨hw, hwO⟩, hwz⟩
        exact ⟨⟨w, hw⟩, hwO, Subtype.ext hwz⟩
      · rintro ⟨w, hwO, rfl⟩
        exact ⟨w, ⟨w.2, hwO⟩, rfl⟩
  let pol : Ω → Circle × V := fun y => (y.1.1.1, ⟨(y.1.2 : ℂ) * (y.1.1.2 : ℂ), y.2.2⟩)
  let polInv : Circle × V → Ω := fun x =>
    ⟨((x.1, dir (x.2 : ℂ)), ‖(x.2 : ℂ)‖), norm_pos_iff.2 fun h => h0 (h ▸ x.2.2), by
      rw [Jordan.norm_mul_dir fun h => h0 (h ▸ x.2.2)]
      exact x.2.2⟩
  have hpol : IsHomeomorph pol := by
    refine isHomeomorph_iff_exists_inverse.2 ⟨by fun_prop, polInv, fun y => ?_, fun x => ?_, ?_⟩
    · refine Subtype.ext (Prod.ext (Prod.ext rfl ?_) ?_)
      · exact Jordan.dir_ofReal_mul y.2.1 _
      · exact Jordan.norm_ofReal_mul_circle y.2.1.le _
    · exact Prod.ext rfl (Subtype.ext (Jordan.norm_mul_dir fun h => h0 (h ▸ x.2.2)))
    · refine ((continuous_fst.prodMk ?_).prodMk (by fun_prop)).subtype_mk _
      exact Jordan.continuousOn_dir.comp_continuous (by fun_prop) fun x h => h0 (h ▸ x.2.2)
  let e : Ω → M := fun y => B.pants (arg (y.1.1.1 : ℂ), g ((y.1.2 : ℂ) * (y.1.1.2 : ℂ)))
  have he : IsOpenEmbedding e := B.isOpenEmbedding_pants.comp
    ((IsOpenEmbedding.id.prodMap hgV).comp hpol.isOpenEmbedding)
  -- the graph
  have hne : ∀ x ∈ K, x.2 ≠ 0 := fun x hx h => h0 (h ▸ hKV x hx)
  have hdirc : ContinuousOn (fun x : Circle × ℂ => (x.1, dir x.2)) K :=
    continuousOn_fst.prodMk (Jordan.continuousOn_dir.comp continuousOn_snd fun x hx => hne x hx)
  let κ : Set (Circle × Circle) := (fun x => (x.1, dir x.2)) '' K
  have hκ : IsCompact κ := hK.image_of_continuousOn hdirc
  let lam : Circle × Circle → ℝ := fun p => ‖(invFunOn (fun x => (x.1, dir x.2)) K p).2‖
  have hlam : ContinuousOn lam κ := by
    refine (continuous_norm.comp continuous_snd).comp_continuousOn ?_
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨(fun x => (x.1, dir x.2)) '' (K ∩ C),
      ((hK.inter_right hC).image_of_continuousOn (hdirc.mono inter_subset_left)).isClosed, ?_⟩
    ext p
    constructor
    · rintro ⟨hp, x, hx, rfl⟩
      refine ⟨⟨x, ⟨hx, ?_⟩, rfl⟩, x, hx, rfl⟩
      simpa [hinj.leftInvOn_invFunOn hx] using hp
    · rintro ⟨⟨x, ⟨hx, hxC⟩, rfl⟩, hκp⟩
      exact ⟨by simpa [hinj.leftInvOn_invFunOn hx] using hxC, hκp⟩
  have hlamK : ∀ x ∈ K, lam (x.1, dir x.2) = ‖x.2‖ := fun x hx => by
    simp only [lam, hinj.leftInvOn_invFunOn hx]
  obtain ⟨h, hh, hmove⟩ := Manifold3.SeifertIsotopy.exists_isotopicThrough_graph_shift hΩ he hκ
    hlam (continuous_const (y := τ)) (by
      rintro _ ⟨x, hx, rfl⟩ l hl
      rw [hlamK x hx] at hl
      refine ⟨?_, hray x hx l hl⟩
      by_contra hl0
      refine h0 ?_
      have := hray x hx 0 (by
        rw [mem_uIcc] at hl ⊢
        rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd (lt_of_lt_of_le (norm_pos_iff.2 (hne x hx)) h1) hl0
        · exact Or.inr ⟨h1.trans (not_lt.1 hl0), norm_nonneg _⟩)
      simpa using this)
  refine ⟨h, hh, fun x hx => ?_⟩
  obtain ⟨y, hy, hye⟩ := hmove (polInv (x.1, ⟨x.2, hKV x hx⟩)) (mem_image_of_mem _ hx)
    (hlamK x hx).symm
  have hxe : e (polInv (x.1, ⟨x.2, hKV x hx⟩)) = B.pants (arg (x.1 : ℂ), g x.2) := by
    simp only [e, polInv, Jordan.norm_mul_dir (hne x hx)]
  rw [← hxe, hye]
  simp only [e, hy, polInv]

end Manifold3.SeifertBlocks

end
