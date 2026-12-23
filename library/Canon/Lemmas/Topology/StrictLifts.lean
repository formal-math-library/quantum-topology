import Canon.Lemmas.Topology.FrameTransport

/-!
# Strict lifts of the tangent functor

The tangent functor of a space with frames, `VectInj.FrameSpace.tangent`, sends a frame to the
vector space that it spans and an exit path to its injection. A framing by `ℝᵏ` gives a functor to
the vector spaces with an injection to `ℝᵏ` over the tangent functor,
`VectInj.FrameSpace.Framing.functor`. We show that all such functors come from framings, if they
respect the parametrisation of the exit paths.

## Main definitions

* `VectInj.FrameSpace.IsLift`: the strict lifts of the tangent functor

## Main results

* `VectInj.FrameSpace.IsLift.existsUnique_framing`: a strict lift is given by a unique framing
-/

open CategoryTheory TopologicalSpace
open scoped NNReal

noncomputable section

namespace VectInj.FrameSpace

open Framed

variable {E : FrameSpace} {X : Type} {k l m : ℕ} {frame : X → Σ m, E.Frame m}

variable (frame k) in
/-- The functors from the exit paths of frames to the vector spaces with an injection to `ℝᵏ`. -/
abbrev FunctorToOver : Type := EnrichedFunctor TopCat.{0} (E.Exit frame)
  ((euclidean k).Exit fun V : OverEuclidean k => ⟨V.src.dim, V.incl⟩)

/-- The path of injections into `ℝᵏ` that a functor assigns to an exit path. -/
def FunctorToOver.mapPath (F : FunctorToOver k frame) {x y : X} (p : Path (frame x).2 (frame y).2) :
    Path (E := euclidean k) (F.obj x : OverEuclidean k).incl (F.obj y : OverEuclidean k).incl :=
  (F.map x y).hom p

/-- The functor `F` is a strict lift of the tangent functor to the vector spaces with an injection
to `ℝᵏ`. The path of injections that belongs to an exit path has the same length, and at every time
it is determined by the exit path up to this time. -/
structure IsLift (F : FunctorToOver k frame) : Prop where
  comp_tangent : EnrichedFunctor.comp TopCat.{0} F (tangent _) = tangent frame
  length_mapPath : ∀ (x y : X) (p : Path (frame x).2 (frame y).2), (F.mapPath p).length = p.length
  frame_mapPath : ∀ (x y z : X) (p : Path (frame x).2 (frame y).2)
    (q : Path (frame x).2 (frame z).2) (t : ℝ≥0), (∀ s ≤ t, p.frame s = q.frame s) →
      (F.mapPath p).frame t = (F.mapPath q).frame t

/-- Framings are strict lifts of the tangent functor. -/
theorem Framing.isLift_functor (φ : E.Framing k) (frame : X → Σ m, E.Frame m) :
    IsLift (φ.functor frame) where
  comp_tangent := by
    unfold EnrichedFunctor.comp
    congr 1
  length_mapPath _ _ _ := rfl
  frame_mapPath _ _ _ _ _ t h := congrArg (φ.map _) (h t le_rfl)

/-- The injections and the paths that make up a strict lift. -/
theorem IsLift.exists_eq {F : FunctorToOver k frame} (hF : IsLift F) :
    ∃ (i : ∀ x, (euclidean k).Frame (frame x).1)
      (g : ∀ x y, C(Path (frame x).2 (frame y).2, Path (i x) (i y))),
      (∀ x y p, (g x y p).inj = p.inj) ∧ (∀ x y p, (g x y p).length = p.length) ∧
      (∀ x y z p q t, (∀ s ≤ t, Path.frame p s = Path.frame q s) →
        (g x y p).frame t = (g x z q).frame t) ∧
      ∀ φ : E.Framing k, φ.functor frame = F ↔ (∀ x, φ.map _ (frame x).2 = i x) ∧
        ∀ x y p t, φ.map _ (Path.frame p t) = (g x y p).frame t := by
  obtain ⟨obj, map, map_id, map_comp⟩ := F
  have h : ∃ i : ∀ x, Inj (frame x).1 k,
      obj = fun x => (⟨⟨(frame x).1⟩, i x⟩ : OverEuclidean k) := by
    have h (x : X) : ∃ i : Inj (frame x).1 k,
        (obj x : OverEuclidean k) = (⟨⟨(frame x).1⟩, i⟩ : OverEuclidean k) := by
      have h1 := congrArg (fun G : EnrichedFunctor TopCat.{0} (E.Exit frame) VectInj => G.obj x)
        hF.comp_tangent
      have h2 : (obj x : OverEuclidean k).src = ⟨(frame x).1⟩ := h1
      rcases hx : (obj x : OverEuclidean k) with ⟨V, i⟩
      rw [hx] at h2
      subst h2
      exact ⟨i, rfl⟩
    choose i hi using h
    exact ⟨i, funext hi⟩
  obtain ⟨i, rfl⟩ := h
  obtain ⟨h1, h2, h3⟩ := hF
  have hinj (x y p) : ((map x y).hom p : Path (E := euclidean k) (i x) (i y)).inj = Path.inj p := by
    injection h1 with h3 h4
    exact congrArg (fun f => TopCat.Hom.hom f p) (congrFun (congrFun h4 x) y)
  refine ⟨i, fun x y => (map x y).hom, hinj, h2, h3, fun φ => ⟨fun h => ?_, ?_⟩⟩
  · have hi : i = fun x => φ.map _ (frame x).2 := by
      injection h with h3 h4
      funext x
      have := congrFun h3 x
      injection this with _ h5
      exact h5.symm
    subst hi
    injection h with h3 h4
    refine ⟨fun _ => rfl, fun x y p t => ?_⟩
    have h5 : φ.mapPath p = (map x y).hom p :=
      congrArg (fun f => TopCat.Hom.hom f p) (congrFun (congrFun h4 x) y)
    exact congrArg (Path.frame · t) h5
  · rintro ⟨h, h'⟩
    obtain rfl : i = fun x => φ.map _ (frame x).2 := funext fun x => (h x).symm
    unfold Framing.functor
    congr 1
    funext x y
    refine ConcreteCategory.hom_ext _ _ fun p => Path.ext ?_ ?_ fun t => ?_
    · exact congrArg Subtype.val (hinj x y p).symm
    · exact (h2 x y p).symm
    · exact h' x y p t

/-- The frames of an exit path depend continuously on the path and the time. -/
theorem Path.continuous_frame {x : E.Frame l} {y : E.Frame m} :
    Continuous fun q : Path x y × ℝ≥0 => q.1.frame q.2 := by
  have h : Continuous fun q : Path x y × ℝ≥0 => q.1.1 := continuous_subtype_val.comp continuous_fst
  have h' : Continuous fun q : Path x y × ℝ≥0 => q.1.1.2.1 :=
    continuous_subtype_val.comp (continuous_snd.comp h)
  exact (continuous_snd.comp h').eval continuous_snd

/-- Let `φ` be a function of frames that is continuous along exit paths from `x` to `y`. Then it is
continuous on the frames that a continuous family of such exit paths reaches at a time. -/
theorem Path.continuous_of_family {T Z : Type*} [TopologicalSpace T] [TopologicalSpace Z]
    {x : E.Frame l} {y : E.Frame m} {φ : E.Frame l → T}
    (hφ : Continuous fun q : Path x y × ℝ≥0 => φ (q.1.frame q.2)) {H : Z × ℝ≥0 → E.Frame l}
    (hH : Continuous H) {f : Z → Inj l m} (hf : Continuous f) {r : ℝ≥0} (h₀ : ∀ z, H (z, 0) = x)
    (h₁ : ∀ z t, r ≤ t → H (z, t) = E.restrict (f z) y)
    (h : ∀ z, Monotone fun t => E.stratum (H (z, t))) (t : ℝ≥0) :
    Continuous fun z => φ (H (z, t)) := by
  let p (z : Z) : Path x y := ⟨(f z, ⟨(r, ⟨fun t => H (z, t), hH.comp (Continuous.prodMk_right z)⟩),
    fun t ht => (h₁ z t ht).trans (h₁ z r le_rfl).symm⟩), h₀ z, h₁ z r le_rfl, h z⟩
  have hp : Continuous p := by
    refine (hf.prodMk (Continuous.subtype_mk (continuous_const.prodMk ?_) _)).subtype_mk _
    exact ContinuousMap.continuous_of_continuous_uncurry _ (hH.congr fun _ => rfl)
  exact hφ.comp (hp.prodMk continuous_const)

/-- The exit path `p` up to the time `t`, where it reaches a restriction of the frame `z`. -/
def Path.take {x : E.Frame l} {y : E.Frame m} (p : Path x y) (t : ℝ≥0) {n : ℕ} {z : E.Frame n}
    {f : Inj l n} (h : p.frame t = E.restrict f z) : Path x z :=
  ⟨(f, ⟨(t, p.1.2.1.2.comp ⟨(min · t), continuous_id.min continuous_const⟩), fun _ hs =>
    congrArg p.frame ((min_eq_right hs).trans (min_self t).symm)⟩),
      (congrArg p.frame (min_eq_left zero_le)).trans p.frame_zero,
      (congrArg p.frame (min_self t)).trans h, fun _ _ h => p.stratum_mono (min_le_min_right t h)⟩

/-- **A strict lift of the tangent functor is given by a unique framing**, for frames that span the
tangent spaces (`h₁`, `h₂`), if the continuity of a framing can be tested on exit paths (`h₃`). -/
theorem IsLift.existsUnique_framing {F : FunctorToOver k frame} (hF : IsLift F)
    (h₁ : ∀ z : E.Frame 0, ∃ x, E.base (frame x).2 = z)
    (h₂ : ∀ x {m} (z : E.Frame m), E.base z = E.base (frame x).2 →
      ∃! f, E.restrict f (frame x).2 = z)
    (h₃ : ∀ φ : ∀ m, E.Frame m → (euclidean k).Frame m,
      (∀ {l m} (f : Inj l m) x, φ l (E.restrict f x) = (euclidean k).restrict f (φ m x)) →
        (∀ x y, Continuous fun q : Path (frame x).2 (frame y).2 × ℝ≥0 => φ _ (q.1.frame q.2)) →
          ∀ m, Continuous (φ m)) : ∃! φ : E.Framing k, φ.functor frame = F := by
  obtain ⟨i, g, hinj, hlen, hg, hφ⟩ := hF.exists_eq
  have wd {x y m} (f : Inj m (frame x).1) (f' : Inj m (frame y).1)
      (h : E.restrict f (frame x).2 = E.restrict f' (frame y).2) :
      (euclidean k).restrict f (i x) = (euclidean k).restrict f' (i y) := by
    obtain ⟨e, he, -⟩ := h₂ y (frame x).2 (by
      rw [← E.base_restrict f, h, E.base_restrict])
    obtain rfl : (⟨e.1.comp f.1, e.2.comp f.2⟩ : Inj m (frame y).1) = f' :=
      (h₂ y _ (E.base_restrict f' _)).unique ((E.restrict_comp _ _ _).trans (he ▸ h)) rfl
    let p : Path (frame x).2 (frame y).2 :=
      ⟨(e, .const (frame x).2), rfl, he.symm, fun _ _ _ => le_rfl⟩
    have h0 : (g x y p).frame 0 = (euclidean k).restrict e (i y) :=
      ((g x y p).frame_of_le (hlen x y p).le).trans
        (congrArg ((euclidean k).restrict · (i y)) (hinj x y p))
    rw [← (g x y p).frame_zero, h0]
    exact ((euclidean k).restrict_comp _ _ _).symm
  have h {m} (z : E.Frame m) : ∃ x f, E.restrict f (frame x).2 = z := by
    obtain ⟨x, hx⟩ := h₁ (E.base z)
    exact ⟨x, (h₂ x z hx.symm).exists⟩
  choose x f hx using @h
  let φ (m : ℕ) (z : E.Frame m) : (euclidean k).Frame m := (euclidean k).restrict (f z) (i (x z))
  have hφr {y m} (e : Inj m (frame y).1) :
      φ m (E.restrict e (frame y).2) = (euclidean k).restrict e (i y) := wd _ _ (hx _)
  have hr {l m} (e : Inj l m) (z : E.Frame m) :
      φ l (E.restrict e z) = (euclidean k).restrict e (φ m z) := by
    conv_lhs => rw [← hx z, ← E.restrict_comp, hφr]
    exact (euclidean k).restrict_comp _ _ _
  have hp {y z} (p : Path (frame y).2 (frame z).2) (t : ℝ≥0) :
      φ _ (p.frame t) = (g y z p).frame t := by
    let q := p.take t (hx (p.frame t)).symm
    rw [hg _ _ _ p q t fun s hs => congrArg p.frame (min_eq_left hs).symm,
      (g _ _ q).frame_of_le (t := t) (hlen _ _ q).le, hinj]
    rfl
  have hcont := h₃ φ hr fun y z => by
    simp only [hp]
    exact Path.continuous_frame.comp ((g y z).continuous.prodMap continuous_id)
  refine ⟨⟨fun m => ⟨φ m, hcont m⟩, hr⟩, (hφ _).2 ⟨fun y => ?_, fun _ _ p t => hp p t⟩,
    fun ψ hψ => ?_⟩
  · conv_lhs => rw [← E.restrict_id (frame y).2]
    exact (hφr _).trans ((euclidean k).restrict_id _)
  · have h (m : ℕ) : ψ.map m = ⟨φ m, hcont m⟩ := ContinuousMap.ext fun z => by
      conv_lhs => rw [← hx z, ψ.map_restrict, ((hφ ψ).1 hψ).1]
      rfl
    obtain ⟨ψ, _⟩ := ψ
    obtain rfl := funext h
    rfl

end VectInj.FrameSpace
