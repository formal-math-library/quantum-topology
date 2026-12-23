import Canon.Surface.TrackDouble
import Mathlib.Topology.Order

/-!
# A model for the double of a region with simple sides

Suppose that the points of a region `R` and of its smooth sides form a set `Y` of the surface in
which small neighbourhoods meet `R` in connected sets, so that no side is seen twice from `R`.  If
`Y` is the closed upper half of a subset `T` of the plane that is symmetric in the horizontal axis,
with the sides on the axis, then the double of `R` is `T`.

## Main results

* `Surface.TrackDouble.doubleHomeomorphOfSymmetric`: that homeomorphism.
* `Surface.TrackDouble.doubleHomeomorphOfModel`: the case of the plane without points of the axis.
-/

open Filter Set Topology

universe u

noncomputable section

namespace Surface.TrackDouble

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

theorem tendsto_ray_nhds (p : S × EuclideanSpace ℝ (Fin 2)) :
    Tendsto (ray p) (𝓝[>] 0) (𝓝 p.1) := by
  let φ := chartAt (EuclideanSpace ℝ (Fin 2)) p.1
  have h1 : Tendsto (fun t : ℝ => φ p.1 + t • p.2) (𝓝[>] 0) (𝓝 (φ p.1)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    simpa using ((continuous_id.smul continuous_const).const_add (φ p.1)).tendsto (0 : ℝ)
  exact (φ.tendsto_symm (mem_chart_source _ p.1)).comp h1

variable {τ R Y : Set S}

/-- Segments from feet near a point start in one component near that point. -/
theorem exists_startsIn_component
    (hconn : ∀ x ∈ Y, ∀ W ∈ 𝓝 x, ∃ V ⊆ W, IsOpen V ∧ x ∈ V ∧ IsPreconnected (V ∩ R))
    {W : Set S} (hW : IsOpen W) {x : S} (hxY : x ∈ Y) (hxW : x ∈ W) :
    ∃ V ⊆ W, IsOpen V ∧ x ∈ V ∧ ∀ p : S × EuclideanSpace ℝ (Fin 2), p.1 ∈ V → StartsIn p R →
      (∀ᶠ t in 𝓝[>] 0, ray p t ∈ V ∩ R) ∧
        ∀ y ∈ V ∩ R, StartsIn p (connectedComponentIn (W ∩ R) y) := by
  obtain ⟨V, hVW, hV, hxV, hpre⟩ := hconn x hxY W (hW.mem_nhds hxW)
  refine ⟨V, hVW, hV, hxV, fun p hp hstart => ?_⟩
  have hev : ∀ᶠ t in 𝓝[>] 0, ray p t ∈ V ∩ R :=
    ((tendsto_ray_nhds p).eventually (hV.mem_nhds hp)).and hstart
  refine ⟨hev, fun y hy => hev.mono fun t ht => ?_⟩
  exact hpre.subset_connectedComponentIn hy (inter_subset_inter_left R hVW) ht

variable (hconn : ∀ x ∈ Y, ∀ W ∈ 𝓝 x, ∃ V ⊆ W, IsOpen V ∧ x ∈ V ∧ IsPreconnected (V ∩ R))
  (hfoot : ∀ p : CutPoint τ R, p.1.1 ∈ Y)

include hconn hfoot in
theorem sameSide_of_foot_eq (p q : CutPoint τ R) (h : p.1.1 = q.1.1) : SameSide p q := by
  refine ⟨h, fun W hW hx => ?_⟩
  obtain ⟨V, -, -, hxV, H⟩ := exists_startsIn_component hconn hW (hfoot p) hx
  obtain ⟨hev, hp⟩ := H p.1 hxV p.2.1
  obtain ⟨t, ht⟩ := hev.exists
  exact ⟨_, hp _ ht, (H q.1 (h ▸ hxV) q.2.1).2 _ ht⟩

include hconn hfoot in
theorem continuous_foot_of_model : Continuous fun p : CutPoint τ R => p.1.1 := by
  rw [continuous_def]
  intro W hW
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  obtain ⟨V, -, -, hxV, H⟩ := exists_startsIn_component hconn hW (hfoot p) hp
  obtain ⟨hev, hp'⟩ := H p.1 hxV p.2.1
  obtain ⟨t, ht⟩ := hev.exists
  exact ⟨_, fun q hq => hq.1, TopologicalSpace.isOpen_generateFrom_of_mem ⟨W, _, hW, rfl⟩,
    hp, hp' _ ht⟩

variable (hside : ∀ x : Y, ∃ v, StartsIn ((x : S), v) R ∧
  ((x : S) ∈ R ∨ (x : S) ∈ τ ∧ IsTransverse τ (x : S) v))

/-- A chosen pair over a point of the model. -/
def pointOver (x : Y) : CutPoint τ R :=
  ⟨((x : S), (hside x).choose), (hside x).choose_spec⟩

include hconn in
theorem continuous_pointOver : Continuous (pointOver hside) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro N ⟨W, y, hW, rfl⟩
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hxW, hx⟩
  obtain ⟨V, hVW, hV, hxV, H⟩ := exists_startsIn_component hconn hW x.2 hxW
  obtain ⟨t, ht, hty⟩ := ((H _ hxV (pointOver hside x).2.1).1.and hx).exists
  filter_upwards [(hV.preimage continuous_subtype_val).mem_nhds hxV] with x' hx'
  have hx'' : (x' : S) ∈ V := hx'
  refine ⟨hVW hx'', ((H (pointOver hside x').1 hx'' (pointOver hside x').2.1).2 _ ht).mono
    fun s hs => ?_⟩
  exact (connectedComponentIn_eq hty).symm.subset hs

/-- The plane folded onto the closed upper half-plane. -/
def foldUp (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := !₂[q 0, |q 1|]

/-- The reflection in the horizontal axis when `b` holds. -/
def flipDown (b : Bool) (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if b then !₂[q 0, -q 1] else q

theorem continuous_vec₂ {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => (!₂[f x, g x] : EuclideanSpace ℝ (Fin 2)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> simpa)

variable {T : Set (EuclideanSpace ℝ (Fin 2))} (hT : ∀ q ∈ T, flipDown true q ∈ T)
  (e : Y ≃ₜ ↥(T ∩ {q | 0 ≤ q 1})) (he : ∀ x : Y, (x : S) ∈ τ ↔ (e x).1 1 = 0)

include hT in
theorem flipDown_mem (b : Bool) {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ T) :
    flipDown b q ∈ T := by
  cases b
  · exact hq
  · exact hT q hq

include hT in
theorem foldUp_mem {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ T) :
    foldUp q ∈ T ∩ {q | 0 ≤ q 1} := by
  refine ⟨?_, by simp [foldUp]⟩
  rcases le_total 0 (q 1) with h | h
  · rwa [show foldUp q = q by ext i; fin_cases i <;> simp [foldUp, abs_of_nonneg h]]
  · rw [show foldUp q = flipDown true q by
      ext i; fin_cases i <;> simp [foldUp, flipDown, abs_of_nonpos h]]
    exact hT q hq

theorem foldUp_flipDown (b : Bool) (q : ↥(T ∩ {q | 0 ≤ q 1})) :
    foldUp (flipDown b q.1) = q.1 := by
  have h : (0 : ℝ) ≤ q.1 1 := q.2.2
  ext i; fin_cases i <;> cases b <;> simp [foldUp, flipDown, abs_of_nonneg h]

/-- The point of the closed upper half-plane part that lies under a point of the plane. -/
def underPoint (q : T) : Y := e.symm ⟨foldUp q, foldUp_mem hT q.2⟩

/-- The double of a region modelled on the closed upper half of a symmetric set is that set. -/
def doubleHomeomorphOfSymmetric : Double τ R ≃ₜ ↥T where
  toFun := Quot.lift
    (fun p => ⟨flipDown p.2 (e ⟨p.1.1.1, hfoot p.1⟩).1, flipDown_mem hT _ (e _).2.1⟩) (by
    rintro ⟨p, a⟩ ⟨q, b⟩ ⟨⟨hpq, -⟩, hab⟩
    refine Subtype.ext ?_
    dsimp only at hab ⊢
    have hY : (⟨p.1.1, hfoot p⟩ : Y) = ⟨q.1.1, hfoot q⟩ := Subtype.ext hpq
    rcases hab with rfl | hτ
    · rw [hY]
    · have hz : (e ⟨p.1.1, hfoot p⟩).1 1 = 0 := (he _).1 hτ
      rw [← hY]
      ext i; fin_cases i <;> cases a <;> cases b <;> simp [flipDown, hz])
  invFun q := if 0 ≤ q.1 1 then Quot.mk _ (pointOver hside (underPoint hT e q), false)
    else Quot.mk _ (pointOver hside (underPoint hT e q), true)
  left_inv := by
    rintro ⟨p, b⟩
    dsimp only
    have hunder : underPoint hT e ⟨_, flipDown_mem hT b (e ⟨p.1.1, hfoot p⟩).2.1⟩ =
        ⟨p.1.1, hfoot p⟩ := by
      rw [underPoint, Homeomorph.symm_apply_eq]
      exact Subtype.ext (foldUp_flipDown b _)
    have hnn : (0 : ℝ) ≤ (e ⟨p.1.1, hfoot p⟩).1 1 := (e _).2.2
    have hsame : SameSide (pointOver hside
        (underPoint hT e ⟨_, flipDown_mem hT b (e ⟨p.1.1, hfoot p⟩).2.1⟩)) p :=
      sameSide_of_foot_eq hconn hfoot _ _ (congrArg Subtype.val hunder)
    split_ifs with h <;> refine Quot.sound ⟨hsame, ?_⟩ <;> cases b
    · exact Or.inl rfl
    · refine Or.inr ?_
      rw [show (pointOver hside (underPoint hT e ⟨_, flipDown_mem hT true
        (e ⟨p.1.1, hfoot p⟩).2.1⟩)).1.1 = p.1.1 from congrArg Subtype.val hunder]
      refine (he ⟨p.1.1, hfoot p⟩).2 ?_
      simp [flipDown] at h
      linarith
    · exfalso; simp [flipDown] at h; linarith
    · exact Or.inl rfl
  right_inv q := by
    have hval : e (underPoint hT e q) = ⟨foldUp q, foldUp_mem hT q.2⟩ := e.apply_symm_apply _
    by_cases h : 0 ≤ q.1 1
    · simp only [if_pos h]
      refine Subtype.ext ?_
      show flipDown false (e (underPoint hT e q)).1 = q.1
      rw [hval]
      ext i; fin_cases i <;> simp [flipDown, foldUp, abs_of_nonneg h]
    · simp only [if_neg h]
      refine Subtype.ext ?_
      show flipDown true (e (underPoint hT e q)).1 = q.1
      rw [hval]
      ext i; fin_cases i <;> simp [flipDown, foldUp, abs_of_neg (not_le.1 h)]
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    refine Continuous.subtype_mk ?_ _
    refine continuous_prod_of_discrete_right.2 fun b => ?_
    have h : Continuous fun p : CutPoint τ R => (e ⟨p.1.1, hfoot p⟩).1 :=
      continuous_subtype_val.comp
        (e.continuous.comp ((continuous_foot_of_model hconn hfoot).subtype_mk _))
    cases b
    · simpa [flipDown] using h
    · simpa [flipDown] using continuous_vec₂
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp h)
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp h).neg
  continuous_invFun := by
    have hunder : Continuous (underPoint hT e) :=
      e.symm.continuous.comp ((continuous_vec₂ (EuclideanSpace.proj (0 : Fin 2)).continuous
        (EuclideanSpace.proj (1 : Fin 2)).continuous.abs |>.comp continuous_subtype_val).subtype_mk
          _)
    have hc (b : Bool) : Continuous fun q : T =>
        (Quot.mk _ (pointOver hside (underPoint hT e q), b) : Double τ R) :=
      continuous_quot_mk.comp (((continuous_pointOver hconn hside).comp hunder).prodMk
        continuous_const)
    refine continuous_if_le continuous_const
      ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val)
      (hc false).continuousOn (hc true).continuousOn fun q hq => ?_
    refine Quot.sound ⟨sameSide_of_foot_eq hconn hfoot _ _ rfl, Or.inr ?_⟩
    refine (he (underPoint hT e q)).2 ?_
    rw [underPoint, e.apply_symm_apply]
    have hq' : q.1 1 = 0 := hq.symm
    simp [foldUp, hq']

/-- The double of a region modelled on the closed upper half-plane without some boundary points
is the plane without those points. -/
def doubleHomeomorphOfModel (hT : {q | q 1 ≠ 0} ⊆ T) (e : Y ≃ₜ ↥(T ∩ {q | 0 ≤ q 1}))
    (he : ∀ x : Y, (x : S) ∈ τ ↔ (e x).1 1 = 0) : Double τ R ≃ₜ ↥T :=
  doubleHomeomorphOfSymmetric hconn hfoot hside (fun q hq => by
    by_cases h : q 1 = 0
    · rwa [show flipDown true q = q by ext i; fin_cases i <;> simp [flipDown, h]]
    · exact hT (by simpa [flipDown] using h)) e he

end Surface.TrackDouble
