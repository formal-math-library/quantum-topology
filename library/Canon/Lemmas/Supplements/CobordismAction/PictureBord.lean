import Canon.Bordism.Higher.FramedAction
import Canon.HigherFusion.Ribbon.Picture

/-!
# Framed bordisms with a picture

A cell is a family of boxes in `ℝ³`, cut along intervals in each of the three directions.  A picture
to a cell on a framed bordism of dimension three is a smooth map from an open part of the bordism to
the part of the box over the gaps of the first two directions.  The fibres of its first two
coordinates are curves, so this part is a neighbourhood of disjoint strands, with a trivialisation
of their normal planes: the gaps that it meets name the strands.  The last coordinate moves along
the strands and marks the places where it passes an interval.  The derivative, written in the
framing of the bordism, is joined to the identity by a path of matrices of positive determinant.

The pictures `HigherFusion.Picture` between cells are these for boxes in place of bordisms.  Here
the bordisms are those of the triple simplicial space of framed bordisms, and the pictures restrict,
pull back and form unions with them.

## Main definitions

* `Supplements.IsPicture`: the pictures on a family of framed bordisms.
* `Supplements.PictureTuple`: tuples of disjoint framed bordisms with pictures.
* `Supplements.pictureGamma`: their `Γ`-object of triple simplicial spaces.
-/

open scoped ContDiff Matrix Topology
open CategoryTheory Opposite Bundle HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {l l' m m' : ℕ} {k k' : Fin 3 → ℕ}

/-- The graph space of the families of framed bordisms of dimension three. -/
abbrev FramedGraph (l : ℕ) : Type :=
  GraphInf (EuclideanSpace ℝ (Fin 3)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 l

/-- The family of manifolds under a subset of the graph space. -/
abbrev FramedGraph.support (G : Set (FramedGraph l)) : Set (TotalInf 3 l) :=
  GraphInf.support _ _ G

/-- The tuples of disjoint framed bordisms of dimension three, cut in three directions. -/
abbrev FramedTuple (m : ℕ) (k : Fin 3 → ℕ) (l : ℕ) : Type :=
  StableStrTuple (EuclideanSpace ℝ (Fin 3)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3)))
    3 3 m k l

/-- The coordinates of a point of a graph in the framing: the image in `ℝ³` of the tangent
vector. -/
def frameValue (z : FramedGraph l) : Fin 3 → ℝ :=
  WithLp.ofLp (p := 2) (V := Fin 3 → ℝ) z.2.snd

/-- The points of a picture: a point of a bordism, its image in space, and a path of matrices. -/
abbrev PicturePoint (l : ℕ) : Type :=
  TotalInf 3 l × (Fin 3 → ℝ) × C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ)

/-- The point of the space with parameters under a point of a picture, over an operator. -/
def PicturePoint.target {d : ℕ} (θ : Fin (l + 1) →o Fin (d + 1)) (z : PicturePoint l) :
    SpacePoint d :=
  (z.2.1, ExtSimplex.map θ z.1.2.2)

/-- The first `r` of the coordinates in `ℝ^∞`, with the times and the parameter. -/
def headPoint (r : ℕ) (x : TotalInf 3 l) : Ambient r 3 l :=
  (fun i => x.1 i, x.2.1, x.2.2.1)

/-- The first `r` coordinates of a vector tangent to a member of a family. -/
def headVector (l r : ℕ) (v : (ℕ → ℝ) × (Fin 3 → ℝ)) : Ambient r 3 l :=
  (fun i => v.1 i, v.2, 0)

/-- The point lies over one of the intervals of the direction `i`. -/
def InCut (I : ∀ i : Fin 3, IntSimplex (k i) l) (i : Fin 3) (x : TotalInf 3 l) : Prop :=
  ∃ j, (I i).a j x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (I i).b j x.2.2

/-- Near the point `z` the picture `P` on the manifold under `G` is the graph of a smooth map to
space and of a continuous family of paths of matrices; the path at `z` begins with the derivative
of the map, written in the framing. -/
def IsSmoothPictureAt (G : Set (FramedGraph l)) (P : Set (PicturePoint l)) (z : PicturePoint l) :
    Prop :=
  ∃ (r : ℕ) (ψ : Ambient r 3 l → Fin 3 → ℝ)
    (A : TotalInf 3 l → C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ)),
    (∀ᶠ e in 𝓝 (headPoint r z.1), ContDiffAt ℝ ∞ ψ e) ∧ ContinuousAt A z.1 ∧
    (∀ᶠ x in 𝓝 z.1, x ∈ FramedGraph.support G →
      ∀ u, (x, u) ∈ P ↔ u = (ψ (headPoint r x), A x)) ∧
    ∀ w ∈ G, w.1.1 = z.1 →
      fderiv ℝ ψ (headPoint r z.1) (headVector l r w.1.2) = z.2.2 0 *ᵥ frameValue w

/-- A picture to the cell `J`, over the operator `θ` on the parameters, on the family of framed
bordisms with graph `G` and intervals `I`: the set `P` of triples of a point of a bordism, its image
in `ℝ³` and a path of matrices. -/
structure IsPicture (J : Cell) (θ : Fin (l + 1) →o Fin (J.dim + 1))
    (I : ∀ i : Fin 3, IntSimplex (k i) l) (G : Set (FramedGraph l)) (P : Set (PicturePoint l)) :
    Prop where
  /-- The points lie on the bordisms. -/
  support : ∀ z ∈ P, z.1 ∈ FramedGraph.support G
  /-- On an open part of the bordisms the picture is a smooth map with paths from its derivative. -/
  smooth : ∀ z ∈ P, IsSmoothPictureAt G P z
  /-- The image lies over the gaps of the first two directions of the cell. -/
  mapsTo : ∀ z ∈ P, z.target θ ∈ J.tubeSpace
  /-- After the time zero the paths run through matrices of positive determinant. -/
  det_pos : ∀ z ∈ P, ∀ t, 0 < t → 0 < (z.2.2 t).det
  /-- The paths end at the identity. -/
  path_one : ∀ z ∈ P, z.2.2 1 = 1
  /-- The first two coordinates are submersive. -/
  submersion : ∀ z ∈ P, ∀ w : Fin 3 → ℝ,
    ∃ v, (z.2.2 0 *ᵥ v) 0 = w 0 ∧ (z.2.2 0 *ᵥ v) 1 = w 1
  /-- The height rests on a strand only over an interval of the cell, and is stationary there. -/
  singular : ∀ z ∈ P, (z.2.2 0).det = 0 →
    J.InSlab 2 (z.target θ) ∧ ∀ v, (z.2.2 0 *ᵥ v) 2 = 0
  /-- The strands avoid the places where the bordisms are cut in the first two directions. -/
  avoids : ∀ z ∈ P, ¬ InCut I 0 z.1 ∧ ¬ InCut I 1 z.1
  /-- The strands cross the places where the bordisms are cut in the last direction, over intervals
  of the cell and with a height that is constant along the cut. -/
  cut : ∀ z ∈ P, InCut I 2 z.1 → J.InSlab 2 (z.target θ) ∧
    (∀ w ∈ G, w.1.1 = z.1 → w.1.2.2 2 = 0 → (z.2.2 0 *ᵥ frameValue w) 2 = 0) ∧
    ∀ u : Fin 3 → ℝ, ∃ w ∈ G, w.1.1 = z.1 ∧ w.1.2.2 2 = 0 ∧
      (z.2.2 0 *ᵥ frameValue w) 0 = u 0 ∧ (z.2.2 0 *ᵥ frameValue w) 1 = u 1
  /-- Next to the rest of the bordisms the image is next to the intervals of the first two
  directions. -/
  collapse : ∀ x ∈ FramedGraph.support G, (∀ z ∈ P, z.1 ≠ x) → ∀ O, IsOpen O →
    (∀ y ∈ boxFamily J.I, J.InSlab 0 y ∨ J.InSlab 1 y → y ∈ O) →
      ∀ᶠ x' in 𝓝 x, ∀ z ∈ P, z.1 = x' → z.target θ ∈ O

section Local

variable {J : Cell} {θ : Fin (l + 1) →o Fin (J.dim + 1)}

/-- The map of ambient spaces keeps the vectors tangent to the members. -/
theorem map_headVector (r : ℕ) (f : Fin (l' + 1) → Fin (l + 1)) (v : (ℕ → ℝ) × (Fin 3 → ℝ)) :
    Ambient.map r 3 f (headVector l' r v) = headVector l r v := by
  rw [Ambient.map_apply]
  simp [headVector]

/-- The maps of `ℝ^∞ × ℝ³` with parameters are continuous. -/
theorem continuous_totalInf_map (f : Fin (l' + 1) → Fin (l + 1)) :
    Continuous (TotalInf.map (d := 3) f) :=
  continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    ((ExtSimplex.continuous_map f).comp (continuous_snd.comp continuous_snd)))

/-- The map of `ℝ^∞ × ℝ³` with parameters that belongs to the identity is the identity. -/
theorem totalInf_map_id (x : TotalInf 3 l) :
    TotalInf.map (OrderHom.id : Fin (l + 1) →o Fin (l + 1)) x = x :=
  Prod.ext rfl (Prod.ext rfl (ExtSimplex.map_id x.2.2))

/-- A picture is smooth at a point near which it is the pullback of one that is smooth at the image
point. -/
theorem IsSmoothPictureAt.of_local {f : Fin (l' + 1) → Fin (l + 1)} {G : Set (FramedGraph l)}
    {P : Set (PicturePoint l)} {G' : Set (FramedGraph l')} {P' : Set (PicturePoint l')}
    {z : PicturePoint l'} (h : IsSmoothPictureAt G P (TotalInf.map f z.1, z.2))
    (hM : ∀ᶠ x in 𝓝 z.1, x ∈ FramedGraph.support G' → TotalInf.map f x ∈ FramedGraph.support G)
    (hP : ∀ᶠ x in 𝓝 z.1, ∀ u, (x, u) ∈ P' ↔ (TotalInf.map f x, u) ∈ P)
    (hG : ∀ w ∈ G', w.1.1 = z.1 → GraphInf.map f w ∈ G) : IsSmoothPictureAt G' P' z := by
  obtain ⟨r, ψ, A, hψ, hA, hloc, hd⟩ := h
  have hmap : ∀ᶠ e in 𝓝 (headPoint r z.1), ContDiffAt ℝ ∞ (fun e => ψ (Ambient.map r 3 f e)) e :=
    ((Ambient.map r 3 f).continuous.continuousAt.eventually hψ).mono fun e he =>
      he.comp e (Ambient.map r 3 f).contDiff.contDiffAt
  refine ⟨r, fun e => ψ (Ambient.map r 3 f e), fun x => A (TotalInf.map f x), hmap,
    ContinuousAt.comp (g := A) hA (continuous_totalInf_map f).continuousAt, ?_, fun w hw hwz => ?_⟩
  · filter_upwards [hM, hP, (continuous_totalInf_map f).continuousAt.eventually hloc]
      with x h₁ h₂ h₃ hx u
    exact (h₂ u).trans (h₃ (h₁ hx) u)
  · have h₁ := hd _ (hG w hw hwz) (congrArg (TotalInf.map f) hwz)
    have hψ' : HasFDerivAt ψ (fderiv ℝ ψ (headPoint r (TotalInf.map f z.1)))
        (Ambient.map r 3 f (headPoint r z.1)) :=
      (hψ.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h₂ : fderiv ℝ (fun e => ψ (Ambient.map r 3 f e)) (headPoint r z.1) =
        (fderiv ℝ ψ (headPoint r (TotalInf.map f z.1))).comp (Ambient.map r 3 f) :=
      (hψ'.comp (headPoint r z.1) (Ambient.map r 3 f).hasFDerivAt).fderiv
    rw [h₂, ContinuousLinearMap.comp_apply, map_headVector]
    exact h₁

/-- The point of the space with parameters under a point of a picture which is moved along an
operator. -/
theorem target_map (f : Fin (l' + 1) →o Fin (l + 1)) (z : PicturePoint l') :
    z.target (θ.comp f) = PicturePoint.target θ (TotalInf.map f z.1, z.2) :=
  Prod.ext rfl (ExtSimplex.map_comp f θ z.1.2.2)

/-- A family of framed bordisms which near each of its points is the pullback of one of several
families with pictures has the picture pulled back from these. -/
theorem IsPicture.of_local {ι : Type*} {f : Fin (l' + 1) →o Fin (l + 1)}
    {I : ∀ i : Fin 3, IntSimplex (k i) l} {G : ι → Set (FramedGraph l)}
    {P : ι → Set (PicturePoint l)} (h : ∀ β, IsPicture J θ I (G β) (P β))
    {I' : ∀ i : Fin 3, IntSimplex (k' i) l'} {G' : Set (FramedGraph l')}
    {P' : Set (PicturePoint l')} (hI : ∀ i x, InCut I' i x → InCut I i (TotalInf.map f x))
    (hP' : ∀ z ∈ P', z.1 ∈ FramedGraph.support G')
    (hloc : ∀ x ∈ FramedGraph.support G', ∃ β,
      (∀ᶠ y in 𝓝 x, y ∈ FramedGraph.support G' →
        TotalInf.map f y ∈ FramedGraph.support (G β)) ∧
      (∀ᶠ y in 𝓝 x, ∀ u, (y, u) ∈ P' ↔ (TotalInf.map f y, u) ∈ P β) ∧
      ∀ w : FramedGraph l', w.1.1 = x → (w ∈ G' ↔ GraphInf.map f w ∈ G β)) :
    IsPicture J (θ.comp f) I' G' P' := by
  have key : ∀ z ∈ P', ∃ β, (TotalInf.map f z.1, z.2) ∈ P β ∧
      IsSmoothPictureAt G' P' z ∧
      ∀ w : FramedGraph l', w.1.1 = z.1 → (w ∈ G' ↔ GraphInf.map f w ∈ G β) := fun z hz => by
    obtain ⟨β, h₁, h₂, h₃⟩ := hloc z.1 (hP' z hz)
    have hz' : (TotalInf.map f z.1, z.2) ∈ P β := (h₂.self_of_nhds z.2).1 hz
    exact ⟨β, hz', ((h β).smooth _ hz').of_local h₁ h₂ fun w hw hwz => (h₃ w hwz).1 hw, h₃⟩
  refine ⟨hP', fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_,
    fun z hz => ?_, fun z hz => ?_, fun z hz hcut => ?_, fun x hx hoff O hO hslab => ?_⟩
  · obtain ⟨β, -, hs, -⟩ := key z hz
    exact hs
  · obtain ⟨β, hz', -, -⟩ := key z hz
    rw [target_map]
    exact (h β).mapsTo (TotalInf.map f z.1, z.2) hz'
  · obtain ⟨β, hz', -, -⟩ := key z hz
    exact (h β).det_pos (TotalInf.map f z.1, z.2) hz'
  · obtain ⟨β, hz', -, -⟩ := key z hz
    exact (h β).path_one (TotalInf.map f z.1, z.2) hz'
  · obtain ⟨β, hz', -, -⟩ := key z hz
    exact (h β).submersion (TotalInf.map f z.1, z.2) hz'
  · obtain ⟨β, hz', -, -⟩ := key z hz
    rw [target_map]
    exact (h β).singular (TotalInf.map f z.1, z.2) hz'
  · obtain ⟨β, hz', -, -⟩ := key z hz
    exact ⟨fun hc => ((h β).avoids _ hz').1 (hI 0 _ hc),
      fun hc => ((h β).avoids _ hz').2 (hI 1 _ hc)⟩
  · obtain ⟨β, hz', -, hG⟩ := key z hz
    obtain ⟨h₁, h₂, h₃⟩ := (h β).cut _ hz' (hI 2 _ hcut)
    rw [target_map]
    refine ⟨h₁, fun w hw hwz h0 => h₂ _ ((hG w hwz).1 hw) (congrArg (TotalInf.map f) hwz) h0,
      fun u => ?_⟩
    obtain ⟨w, hw, hwz, h0, hu⟩ := h₃ u
    have hw' : GraphInf.map f (((z.1, w.1.2), w.2) : FramedGraph l') = w :=
      Prod.ext (Prod.ext hwz.symm rfl) rfl
    exact ⟨((z.1, w.1.2), w.2), (hG _ rfl).2 (hw'.symm ▸ hw), rfl, h0, hu⟩
  · obtain ⟨β, h₁, h₂, -⟩ := hloc x hx
    have := (h β).collapse (TotalInf.map f x) (h₁.self_of_nhds hx)
      (fun z hz hzx => hoff (x, z.2) ((h₂.self_of_nhds z.2).2 (hzx ▸ hz)) rfl) O hO hslab
    filter_upwards [h₂, (continuous_totalInf_map f).continuousAt.eventually this]
      with y hy hy' z hz hzy
    rw [target_map]
    subst hzy
    exact hy' _ ((hy z.2).1 hz) rfl

end Local

/-- The first `r` coordinates of a point of `ℝ^∞`. -/
def headTotal (r : ℕ) (x : TotalInf 3 l) : Total r 3 l := (fun i => x.1 i, x.2)

/-- The first coordinates depend continuously on the point. -/
theorem continuous_headTotal (r : ℕ) : Continuous (headTotal (l := l) r) :=
  (continuous_pi fun i : Fin r => (continuous_apply (i : ℕ)).comp continuous_fst).prodMk
    continuous_snd

/-- A vector extended by zero has its coordinates as first coordinates. -/
theorem headTotal_toInf {r : ℕ} (x : Total r 3 l) : headTotal r x.toInf = x :=
  Prod.ext (funext fun i => by simp [headTotal, Total.toInf, extendZero]) rfl

/-- Near a point of one bordism of a tuple there are no points of the others. -/
theorem eventually_notMem_support (p : FramedTuple m k l) {β γ : Fin m} (h : γ ≠ β)
    {x : TotalInf 3 l} (hx : x ∈ FramedGraph.support (p.1.2 β)) :
    ∀ᶠ y in 𝓝 x, y ∉ FramedGraph.support (p.1.2 γ) := by
  obtain ⟨⟨r, hr⟩, hdisj⟩ := p.2
  obtain ⟨σ, hI, hG⟩ := hr β
  obtain ⟨τ, hI', hG'⟩ := hr γ
  have e : FramedGraph.support (p.1.2 β) = Total.toInf '' σ.M := by
    rw [← hG]
    exact σ.image_graphInf
  have e' : FramedGraph.support (p.1.2 γ) = Total.toInf '' τ.M := by
    rw [← hG']
    exact τ.image_graphInf
  obtain ⟨x₀, hx₀, rfl⟩ := e ▸ hx
  have hc : x₀ ∉ closure τ.M := fun hc => by
    have hbox : x₀.2 ∈ boxFamily τ.I := by
      rw [hI', ← hI]
      exact σ.subset_box x₀ hx₀
    have hγ : x₀.toInf ∈ FramedGraph.support (p.1.2 γ) := by
      rw [e']
      exact Set.mem_image_of_mem _ (τ.isClosed x₀ hc hbox)
    exact Set.disjoint_left.1 (hdisj h) hγ hx
  have hopen : IsOpen (headTotal (l := l) r ⁻¹' (closure τ.M)ᶜ) :=
    isClosed_closure.isOpen_compl.preimage (continuous_headTotal r)
  filter_upwards [hopen.mem_nhds (x := x₀.toInf) (by
    rw [Set.mem_preimage, headTotal_toInf]
    exact hc)] with y hy hyτ
  obtain ⟨y₀, hy₀, rfl⟩ := e' ▸ hyτ
  rw [Set.mem_preimage, headTotal_toInf] at hy
  exact hy (subset_closure hy₀)

/-- The simplices of the bordisms with pictures to the cell `J`: an operator from the parameters to
those of the cell, a tuple of disjoint framed bordisms, and a picture on each of them. -/
def PictureTuple (J : Cell) (m : ℕ) (k : Fin 3 → ℕ) (l : ℕ) : Type :=
  {q : (Fin (l + 1) →o Fin (J.dim + 1)) × FramedTuple m k l × (Fin m → Set (PicturePoint l)) //
    ∀ β, IsPicture J q.1 q.2.1.1.1 (q.2.1.1.2 β) (q.2.2 β)}

namespace PictureTuple

variable {J : Cell}

/-- A simplex is determined by its operator, its bordisms and its pictures. -/
theorem ext {q q' : PictureTuple J m k l} (h₁ : q.1.1 = q'.1.1) (h₂ : q.1.2.1 = q'.1.2.1)
    (h₃ : q.1.2.2 = q'.1.2.2) : q = q' :=
  Subtype.ext (Prod.ext h₁ (Prod.ext h₂ h₃))

/-- The spatial structure map: the pullback along a map of extended simplices. -/
def spatial (f : Fin (l' + 1) →o Fin (l + 1)) (q : PictureTuple J m k l) :
    PictureTuple J m k l' :=
  ⟨(q.1.1.comp f, q.1.2.1.spatial f, fun β => {z | (TotalInf.map f z.1, z.2) ∈ q.1.2.2 β}),
    fun β => by
      refine IsPicture.of_local (ι := Unit) (fun _ => q.2 β) (fun i x hx => hx) (fun z hz => ?_)
        fun x hx => ⟨(), ?_, ?_, fun w hw => Iff.rfl⟩
      · obtain ⟨w, hw, hwz⟩ := (q.2 β).support _ hz
        refine ⟨((z.1, w.1.2), w.2), ?_, rfl⟩
        have : GraphInf.map f (((z.1, w.1.2), w.2) : FramedGraph l') = w :=
          Prod.ext (Prod.ext hwz.symm rfl) rfl
        exact this ▸ hw
      · refine Filter.Eventually.of_forall fun y hy => ?_
        obtain ⟨w, hw, rfl⟩ := hy
        exact ⟨_, hw, rfl⟩
      · exact Filter.Eventually.of_forall fun y u => Iff.rfl⟩

/-- The intervals of a box that is chosen among those of another contain no new cuts. -/
theorem inCut_of_reindex {I : ∀ i : Fin 3, IntSimplex (k i) l}
    {g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)} {i : Fin 3} {x : TotalInf 3 l}
    (h : InCut (fun i => (I i).reindex (g i)) i x) : InCut I i x :=
  h.imp' (g i) fun _ hj => hj

/-- The family of boxes is open. -/
theorem isOpen_boxFamily (I : ∀ i : Fin 3, IntSimplex (k i) l) : IsOpen (boxFamily I) := by
  obtain ⟨W, hW, hWI⟩ := exists_isOpen_ambient_box 0 I
  have : boxFamily I = (fun q : (Fin 3 → ℝ) × ExtSimplex l =>
      Total.toAmbient (((0 : Fin 0 → ℝ), q) : Total 0 3 l)) ⁻¹' W :=
    Set.ext fun q => (hWI (((0 : Fin 0 → ℝ), q) : Total 0 3 l)).symm
  rw [this]
  exact hW.preimage (Total.continuous_toAmbient.comp (continuous_const.prodMk continuous_id))

/-- The simplicial structure map: the part over the box of selected intervals. -/
def reindex (g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)) (q : PictureTuple J m k l) :
    PictureTuple J m k' l :=
  ⟨(q.1.1, q.1.2.1.reindex g, fun β =>
      q.1.2.2 β ∩ {z | z.1.2 ∈ boxFamily fun i => (q.1.2.1.1.1 i).reindex (g i)}),
    fun β => by
      have hmap := totalInf_map_id (l := l)
      refine IsPicture.of_local (ι := Unit) (f := OrderHom.id) (fun _ => q.2 β)
        (fun i x hx => ?_) (fun z hz => ?_)
        fun x hx => ⟨(), ?_, ?_, fun w hw => ?_⟩
      · rw [hmap]
        exact inCut_of_reindex hx
      · obtain ⟨w, hw, hwz⟩ := (q.2 β).support _ hz.1
        have hw' : w.1.1.2 ∈ boxFamily fun i => (q.1.2.1.1.1 i).reindex (g i) := by
          rw [show w.1.1 = z.1 from hwz]
          exact hz.2
        exact ⟨w, ⟨hw, hw'⟩, hwz⟩
      · refine Filter.Eventually.of_forall fun y hy => ?_
        obtain ⟨w, hw, rfl⟩ := hy
        rw [hmap]
        exact ⟨w, hw.1, rfl⟩
      · obtain ⟨w, hw, rfl⟩ := hx
        filter_upwards [((isOpen_boxFamily _).preimage continuous_snd).mem_nhds hw.2] with y hy u
        rw [hmap]
        exact ⟨fun h => h.1, fun h => ⟨h, hy⟩⟩
      · obtain ⟨w', hw', rfl⟩ := hx
        have : GraphInf.map (OrderHom.id : Fin (l + 1) →o Fin (l + 1)) w = w := GraphInf.map_id w
        have hbox : w.1.1.2 ∈ boxFamily fun i => (q.1.2.1.1.1 i).reindex (g i) := by
          rw [hw]
          exact hw'.2
        rw [this]
        exact ⟨fun h => h.1, fun h => ⟨h, hbox⟩⟩⟩

/-- The action of a pointed map: unions over its fibres. -/
def gamma (f : Fin (m + 1) → Fin (m' + 1)) (q : PictureTuple J m k l) : PictureTuple J m' k l :=
  ⟨(q.1.1, q.1.2.1.gamma f, fun j => ⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ), q.1.2.2 β),
    fun j => by
      have hmap := totalInf_map_id (l := l)
      refine IsPicture.of_local (f := OrderHom.id) q.2
        (fun i x hx => ?_) (fun z hz => ?_) fun x hx => ?_
      · rw [hmap]
        exact hx
      · simp only [Set.mem_iUnion] at hz
        obtain ⟨β, hβ, hz⟩ := hz
        obtain ⟨w, hw, hwz⟩ := (q.2 β).support _ hz
        exact ⟨w, Set.mem_iUnion₂.2 ⟨β, hβ, hw⟩, hwz⟩
      · obtain ⟨w, hw, rfl⟩ := hx
        obtain ⟨β, hβ, hw⟩ := Set.mem_iUnion₂.1 hw
        have hnot : ∀ᶠ y in 𝓝 w.1.1, ∀ γ, γ ≠ β →
            y ∉ FramedGraph.support (q.1.2.1.1.2 γ) := by
          rw [Filter.eventually_all]
          intro γ
          by_cases h : γ = β
          · exact Filter.Eventually.of_forall fun y h' => absurd h h'
          · exact (eventually_notMem_support q.1.2.1 h ⟨w, hw, rfl⟩).mono fun y hy _ => hy
        refine ⟨β, hnot.mono fun y hy hyG => ?_, hnot.mono fun y hy u => ?_, fun w' hw' => ?_⟩
        · obtain ⟨w', hw', rfl⟩ := hyG
          obtain ⟨γ, hγ, hw'⟩ := Set.mem_iUnion₂.1 hw'
          obtain rfl : γ = β := by
            by_contra h
            exact hy γ h ⟨w', hw', rfl⟩
          rw [hmap]
          exact ⟨w', hw', rfl⟩
        · rw [hmap]
          refine ⟨fun h => ?_, fun h => Set.mem_iUnion₂.2 ⟨β, hβ, h⟩⟩
          obtain ⟨γ, hγ, h⟩ := Set.mem_iUnion₂.1 h
          obtain rfl : γ = β := by
            by_contra h'
            exact hy γ h' ((q.2 γ).support _ h)
          exact h
        · have : GraphInf.map (OrderHom.id : Fin (l + 1) →o Fin (l + 1)) w' = w' :=
            GraphInf.map_id w'
          rw [this]
          refine ⟨fun h => ?_, fun h => Set.mem_iUnion₂.2 ⟨β, hβ, h⟩⟩
          obtain ⟨γ, hγ, h⟩ := Set.mem_iUnion₂.1 h
          obtain rfl : γ = β := by
            by_contra h'
            exact hnot.self_of_nhds γ h' ⟨w', h, hw'⟩
          exact h⟩

/-- The spatial structure map of the identity is the identity. -/
theorem spatial_id (q : PictureTuple J m k l) : q.spatial OrderHom.id = q :=
  ext rfl (StableStrTuple.spatial_id q.1.2.1) (funext fun β => Set.ext fun z => by
    change (TotalInf.map id z.1, z.2) ∈ q.1.2.2 β ↔ _
    rw [show TotalInf.map id z.1 = z.1 from
      Prod.ext rfl (Prod.ext rfl (ExtSimplex.map_id z.1.2.2))])

/-- The spatial structure map of a composite is the composite. -/
theorem spatial_comp {l'' : ℕ} (f : Fin (l' + 1) →o Fin (l + 1)) (g : Fin (l + 1) →o Fin (l'' + 1))
    (q : PictureTuple J m k l'') : q.spatial (g.comp f) = (q.spatial g).spatial f :=
  ext rfl (StableStrTuple.spatial_comp f g q.1.2.1) (funext fun β => Set.ext fun z => by
    change (TotalInf.map (g ∘ f) z.1, z.2) ∈ q.1.2.2 β ↔
      (TotalInf.map g (TotalInf.map f z.1), z.2) ∈ q.1.2.2 β
    rw [show TotalInf.map (g ∘ f) z.1 = TotalInf.map g (TotalInf.map f z.1) from
      Prod.ext rfl (Prod.ext rfl (ExtSimplex.map_comp f g z.1.2.2))])

/-- The points of a picture lie over the box. -/
theorem mem_box (q : PictureTuple J m k l) {β : Fin m} {z : PicturePoint l} (hz : z ∈ q.1.2.2 β) :
    z.1.2 ∈ boxFamily q.1.2.1.1.1 := by
  obtain ⟨w, hw, hwz⟩ := (q.2 β).support z hz
  obtain ⟨⟨r, hr⟩, -⟩ := q.1.2.1.2
  obtain ⟨σ, hI, hG⟩ := hr β
  rw [← hG] at hw
  obtain ⟨v, rfl⟩ := hw
  rw [← hI, ← hwz]
  exact σ.subset_box v.1.1 v.2.1

/-- Selecting all intervals changes nothing. -/
theorem reindex_id (q : PictureTuple J m k l) : q.reindex (fun _ => OrderHom.id) = q :=
  ext rfl (StableStrTuple.reindex_id q.1.2.1) (funext fun _ => Set.ext fun _ =>
    ⟨fun h => h.1, fun h => ⟨h, q.mem_box h⟩⟩)

/-- Selecting intervals in two steps is selecting along the composite. -/
theorem reindex_comp {k'' : Fin 3 → ℕ} (g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1))
    (h : ∀ i : Fin 3, Fin (k'' i + 1) →o Fin (k' i + 1)) (q : PictureTuple J m k l) :
    (q.reindex g).reindex h = q.reindex fun i => (g i).comp (h i) :=
  ext rfl (StableStrTuple.reindex_comp g h q.1.2.1) (funext fun _ => Set.ext fun _ =>
    ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1,
      boxFamily_reindex_subset (fun i => (q.1.2.1.1.1 i).reindex (g i)) h hz.2⟩, hz.2⟩⟩)

/-- The spatial and the simplicial structure maps commute. -/
theorem spatial_reindex (f : Fin (l' + 1) →o Fin (l + 1))
    (g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)) (q : PictureTuple J m k l) :
    (q.reindex g).spatial f = (q.spatial f).reindex g :=
  ext rfl (StableStrTuple.spatial_reindex f g q.1.2.1) rfl

/-- The identity of `⟨m⟩` acts as the identity. -/
theorem gamma_id (q : PictureTuple J m k l) : q.gamma id = q :=
  ext rfl (StableStrTuple.gamma_id q.1.2.1) (funext fun j => Set.ext fun z => by
    simp only [gamma, id, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨β, hβ, hz⟩ => Fin.succ_injective _ hβ ▸ hz, fun hz => ⟨j, rfl, hz⟩⟩)

/-- The action of pointed maps is compatible with composition. -/
theorem gamma_comp {m'' : ℕ} (f : Fin (m + 1) → Fin (m' + 1)) (g : Fin (m' + 1) → Fin (m'' + 1))
    (hg : g 0 = 0) (q : PictureTuple J m k l) : q.gamma (g ∘ f) = (q.gamma f).gamma g :=
  ext rfl (StableStrTuple.gamma_comp f g hg q.1.2.1) (funext fun j => Set.ext fun z => by
    simp only [gamma, Function.comp_apply, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨β, hβ, hz⟩
      have hne : f β.succ ≠ 0 := fun h0 => by
        rw [h0, hg] at hβ
        exact (Fin.succ_ne_zero j).symm hβ
      obtain ⟨β', hβ'⟩ := Fin.exists_succ_eq.2 hne
      exact ⟨β', by rw [hβ']; exact hβ, β, hβ'.symm, hz⟩
    · rintro ⟨β', hβ', β, hβ, hz⟩
      exact ⟨β, by rw [hβ]; exact hβ', hz⟩)

/-- The action of pointed maps commutes with the spatial structure maps. -/
theorem gamma_spatial (f : Fin (m + 1) → Fin (m' + 1)) (e : Fin (l' + 1) →o Fin (l + 1))
    (q : PictureTuple J m k l) : (q.spatial e).gamma f = (q.gamma f).spatial e :=
  ext rfl (StableStrTuple.gamma_spatial f e q.1.2.1) (funext fun j => Set.ext fun z => by
    simp only [gamma, spatial, Set.mem_iUnion, Set.mem_ofPred_eq])

/-- The action of pointed maps commutes with the simplicial structure maps. -/
theorem gamma_reindex (f : Fin (m + 1) → Fin (m' + 1))
    (g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)) (q : PictureTuple J m k l) :
    (q.reindex g).gamma f = (q.gamma f).reindex g :=
  ext rfl (StableStrTuple.gamma_reindex f g q.1.2.1) (funext fun j => Set.ext fun z => by
    simp only [gamma, reindex, Set.mem_iUnion, Set.mem_inter_iff, exists_and_right]
    rfl)

end PictureTuple

/-- The triple simplicial space of `m`-tuples of disjoint framed bordisms with pictures to a
cell. -/
def pictureTuples (J : Cell) (m : ℕ) : HigherCat.NUpleSimplicialSpace.{0} 3 where
  obj K :=
    { obj := fun L => PictureTuple J m (fun i => (K.unop i).len) L.unop.len
      map := fun f => TypeCat.ofHom (PictureTuple.spatial f.unop.toOrderHom)
      map_id := fun L => by
        ext q : 3
        exact PictureTuple.spatial_id q
      map_comp := fun f g => by
        ext q : 3
        exact PictureTuple.spatial_comp g.unop.toOrderHom f.unop.toOrderHom q }
  map g :=
    { app := fun L => TypeCat.ofHom (PictureTuple.reindex fun i => (g.unop i).toOrderHom)
      naturality := fun L L' f => by
        ext q : 3
        exact (PictureTuple.spatial_reindex f.unop.toOrderHom
          (fun i => (g.unop i).toOrderHom) q).symm }
  map_id K := by
    ext L q : 4
    exact PictureTuple.reindex_id q
  map_comp g h := by
    ext L q : 4
    exact (PictureTuple.reindex_comp (fun i => (g.unop i).toOrderHom)
      (fun i => (h.unop i).toOrderHom) q).symm

/-- The `Γ`-object of framed bordisms with pictures to a cell: a pointed map takes unions over its
fibres. -/
def pictureGamma (J : Cell) : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} 3 where
  obj m := pictureTuples J m
  map f :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom (PictureTuple.gamma f.hom.toFun)
          naturality := fun L L' e => by
            ext q : 3
            exact PictureTuple.gamma_spatial f.hom.toFun e.unop.toOrderHom q }
      naturality := fun K K' g => by
        ext L q : 4
        exact PictureTuple.gamma_reindex f.hom.toFun (fun i => (g.unop i).toOrderHom) q }
  map_id m := by
    ext K L q : 6
    exact PictureTuple.gamma_id q
  map_comp f g := by
    ext K L q : 6
    exact PictureTuple.gamma_comp f.hom.toFun g.hom.toFun g.hom.map_point q

end Supplements
