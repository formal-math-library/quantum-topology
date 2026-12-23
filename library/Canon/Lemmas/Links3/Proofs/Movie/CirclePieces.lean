import Canon.Bridge.Proofs.Knot.Movie.CircleMovie
import Canon.Lemmas.Links3.Proofs.Knot.HandlePieces
import Canon.Lemmas.Links3.Proofs.Knot.PlanarIsotopyPiece
import Canon.Lemmas.TopManifold.DomainImage

/-!
# Births and deaths in a movie have drawings

Let a circle be born or die over a round disc (`Published3.LinkCobordism.IsHandlePiece`).  Then the
part of the surface over this disc is a disc, and its boundary is all that the slice with the circle
has over the round disc.  So a drawing of the slice without the circle becomes one of the slice with
the circle when the circle is added.

## Main results

* `Published3.Links.CirclePieces.isConnected_over`: over the round disc the slice with the circle is
  connected.
* `Published3.Links.CirclePieces.exists_drawing`: drawings of the slice without the circle extend.
-/

noncomputable section

open Filter Knot Set Topology
open Canon (cylinderOver openRoundDisc roundDisc)
open scoped Manifold ContDiff

namespace Published3.Links.CirclePieces

variable {n₀ n₁ : ℕ} {L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁} {S : Knot.LinkCobordism L₀ L₁}
  {a b r : ℝ} {c : EuclideanSpace ℝ (Fin 2)} {k : ℕ}

/-- The surface of a link cobordism has charts in the plane. -/
theorem exists_chart (p : S.carrier) :
    ∃ ψ : OpenPartialHomeomorph S.carrier (EuclideanSpace ℝ (Fin 2)), p ∈ ψ.source := by
  obtain ⟨V, φ, hφ, q, hq, e⟩ := S.exists_chart' p p.2
  let f : V → S.carrier := fun v => ⟨φ v, hφ.mapsTo v.2⟩
  have hf : IsOpenEmbedding f := by
    refine .of_continuous_injective_isOpenMap
      ((hφ.contDiffOn.continuousOn.domRestrict).subtype_mk _)
      (fun v w h => Subtype.ext (hφ.injOn v.2 w.2 (congrArg Subtype.val h))) fun W hW => ?_
    obtain ⟨W', hW', rfl⟩ := hW
    obtain ⟨U, hU, hWU⟩ := hφ.exists_isOpen_image (V' := V ∩ W') inter_subset_left
      (hφ.isOpen.inter hW')
    refine ⟨U, hU, Set.ext fun x => ?_⟩
    have := Set.ext_iff.1 hWU x
    constructor
    · intro hx
      obtain ⟨v, hv, hvx⟩ := this.2 ⟨x.2, hx⟩
      exact ⟨⟨v, hv.1⟩, hv.2, Subtype.ext hvx⟩
    · rintro ⟨v, hv, rfl⟩
      exact (this.1 ⟨v, ⟨v.2, hv⟩, rfl⟩).2
  have : Nonempty V := ⟨⟨q, hq⟩⟩
  refine ⟨(hf.toOpenPartialHomeomorph f).symm.trans
    ((hφ.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans
      LocalIsotopyPiece.coords.symm.toHomeomorph.toOpenPartialHomeomorph), ?_⟩
  have hp : p ∈ range f := ⟨⟨q, hq⟩, Subtype.ext e⟩
  simpa using hp

/-- A part of the surface is a disc: a point is inside the disc exactly when the surface has no
other points near it. -/
theorem norm_lt_one_iff {P : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} (hP : P ⊆ S.carrier)
    (e : P ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (p : P) :
    ‖(e p : EuclideanSpace ℝ (Fin 2))‖ < 1 ↔
      P ∈ 𝓝[S.carrier] (p : EuclideanSpace ℝ (Fin 3) × ℝ) := by
  rw [← mem_ball_zero_iff, ← preimage_coe_mem_nhds_subtype (s := S.carrier) (a := ⟨p, hP p.2⟩)]
  constructor
  · intro h
    let g : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 → S.carrier := fun z =>
      ⟨e.symm ⟨z, Metric.ball_subset_closedBall z.2⟩, hP (e.symm _).2⟩
    have : Nonempty (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := ⟨⟨_, h⟩⟩
    have hg : IsOpenMap g := TopManifold.isOpenMap_of_injective_of_euclidean_charts
      (fun z => ⟨Metric.isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, trivial⟩)
      exists_chart (by fun_prop) fun z w h => Subtype.ext (congrArg Subtype.val
        (e.symm.injective (Subtype.ext (congrArg Subtype.val h :))) :)
    refine mem_of_superset (hg.isOpen_range.mem_nhds ⟨⟨e p, h⟩, by simp [g]⟩) ?_
    rintro _ ⟨z, rfl⟩
    exact (e.symm _).2
  · intro h
    let U : Set S.carrier := interior (Subtype.val ⁻¹' P)
    have hU (x : U) : (x : EuclideanSpace ℝ (Fin 3) × ℝ) ∈ P :=
      interior_subset (s := (Subtype.val ⁻¹' P : Set S.carrier)) x.2
    let g : U → EuclideanSpace ℝ (Fin 2) := fun x => e ⟨x.1, hU x⟩
    have : Nonempty U := ⟨⟨_, mem_interior_iff_mem_nhds.2 h⟩⟩
    have hg : IsOpenMap g := TopManifold.isOpenMap_of_injective_of_euclidean_charts
      (fun x => (exists_chart x.1).imp' (fun ψ =>
        (isOpen_interior.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans ψ)
          fun ψ hψ => by simpa using hψ) (fun y => ⟨.refl _, trivial⟩) (by fun_prop) fun z w h =>
        Subtype.ext (Subtype.ext (congrArg Subtype.val (e.injective (Subtype.ext h)) :))
    have hsub : range g ⊆ Metric.closedBall 0 1 := range_subset_iff.2 fun x => (e _).2
    rw [← interior_closedBall _ one_ne_zero]
    exact interior_maximal hsub hg.isOpen_range ⟨⟨_, mem_interior_iff_mem_nhds.2 h⟩, rfl⟩

/-- If a handle is added over a disc that one of the two slices misses, then the other slice has one
circle over the disc. -/
theorem isConnected_over (h : LinkCobordism.IsHandlePiece S a b c r k) (ha : 0 ≤ a) (hb : b ≤ 1)
    {t d : ℝ} (htd : t = a ∧ d = b ∨ t = b ∧ d = a) {M : Canon.Link} (hM : S.toSlab.IsSliceAt d M)
    (ht : ∀ x ∈ vertCylinder (Metric.closedBall c r), (x, t) ∉ S.carrier) :
    IsConnected (M.image ∩ cylinderOver (roundDisc (c 0, c 1) r)) := by
  obtain ⟨hr, h1, ⟨e⟩, -, p, hp, hpa, hpb, -⟩ := h
  have hab : a ≤ b := (hpa.trans hpb).le
  have hti : t ∈ Icc a b := by
    rcases htd with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [left_mem_Icc.2 hab, right_mem_Icc.2 hab]
  have hdi : d ∈ Icc (0 : ℝ) 1 := by
    rcases htd with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [⟨ha.trans hab, hb⟩, ⟨ha, hab.trans hb⟩]
  have key (m : LinkCobordism.partOver S a b c r) :
      ‖(e m : EuclideanSpace ℝ (Fin 2))‖ < 1 ↔ m.1.2 ≠ d := by
    rw [norm_lt_one_iff (fun q hq => hq.1) e m]
    constructor
    · intro hm hmd
      refine HandlePieces.not_isCriticalPoint hM hmd
        (HandlePieces.isCriticalPoint_of_isLocalExtrOn m.2.1 ?_)
      rcases htd with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact .inr (mem_of_superset hm fun q hq => hq.2.1.2.trans hmd.ge)
      · exact .inl (mem_of_superset hm fun q hq => hmd.le.trans hq.2.1.1)
    · intro hm
      have hmt : m.1.2 ≠ t := fun hmt => ht m.1.1 m.2.2.2 (hmt ▸ m.2.1)
      refine HandlePieces.partOver_mem_nhdsWithin h1 hti ht m.2 ?_ ?_
      · refine m.2.2.1.1.lt_of_ne fun hma => ?_
        rcases htd with ⟨rfl, -⟩ | ⟨-, rfl⟩
        exacts [hmt hma.symm, hm hma.symm]
      · refine m.2.2.1.2.lt_of_ne fun hmb => ?_
        rcases htd with ⟨-, rfl⟩ | ⟨rfl, -⟩
        exacts [hm hmb, hmt hmb]
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 3) := fun y =>
    (e.symm ⟨y, Metric.sphere_subset_closedBall y.2⟩ : EuclideanSpace ℝ (Fin 3) × ℝ).1
  have hsph : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isConnected_sphere (by simp [← Module.finrank_eq_rank]) _ zero_le_one
  have := Subtype.connectedSpace hsph
  have himg : M.image ∩ cylinderOver (roundDisc (c 0, c 1) r) = range f := by
    ext x
    have hx : x ∈ M.image ↔ (x, d) ∈ S.carrier :=
      (Set.ext_iff.1 hM.1 x).symm.trans (and_iff_left hdi)
    rw [mem_inter_iff, hx, HandlePieces.mem_cylinderOver_roundDisc hr]
    constructor
    · rintro ⟨h2, h3⟩
      let m : LinkCobordism.partOver S a b c r := ⟨(x, d), h2, by
        rcases htd with ⟨-, rfl⟩ | ⟨-, rfl⟩
        exacts [right_mem_Icc.2 hab, left_mem_Icc.2 hab], h3⟩
      have hm : ‖(e m : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.1 (e m).2) (not_lt.1 fun h => (key m).1 h rfl)
      exact ⟨⟨e m, mem_sphere_zero_iff_norm.2 hm⟩,
        congrArg (fun q : LinkCobordism.partOver S a b c r => q.1.1) (e.symm_apply_apply m)⟩
    · rintro ⟨y, rfl⟩
      let m := e.symm ⟨y, Metric.sphere_subset_closedBall y.2⟩
      have hm : m.1.2 = d := not_not.1 fun hne => ((key m).2 hne).ne (by
        rw [e.apply_symm_apply]
        exact mem_sphere_zero_iff_norm.1 y.2)
      exact ⟨hm ▸ m.2.1, m.2.2.2⟩
  rw [himg]
  exact isConnected_range (by fun_prop)

/-- **Births and deaths have drawings**: if a circle is born or dies over a disc, then every drawing
of the slice without the circle is part of a drawing of the slice with the circle, in which the
circle is the last one. -/
theorem exists_drawing (h : LinkCobordism.IsHandlePiece S a b c r k) (ha : 0 ≤ a) (hb : b ≤ 1)
    {t d : ℝ} (htd : t = a ∧ d = b ∨ t = b ∧ d = a) {M M' : Canon.Link}
    (hM : S.toSlab.IsSliceAt t M) (hM' : S.toSlab.IsSliceAt d M') (hgen : M'.IsGeneric)
    (ht : ∀ x ∈ vertCylinder (Metric.closedBall c r), (x, t) ∉ S.carrier) {D : Canon.LinkDiagram}
    (V : D.Drawing M) : ∃ V' : D.addCircle.Drawing M',
      V.AgreesOutside V' (openRoundDisc (c 0, c 1) r) ∅ ∅ (fun i => i)
        (fun i => .inr (i.castSucc : Fin (D.numFreeCircles + 1))) ∧
      ∀ s, M'.shadow (V'.freeCircle (Fin.last D.numFreeCircles)).1 s ∈
        openRoundDisc (c 0, c 1) r := by
  obtain ⟨hne, hcirc⟩ := isConnected_over h ha hb htd hM' ht
  obtain ⟨hr, h1, -, ⟨H, -, hH⟩, p, hp, hpa, hpb, -⟩ := h
  have hab : a < b := hpa.trans hpb
  have hi : t ∈ Icc a b ∧ d ∈ Icc a b := by
    rcases htd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨left_mem_Icc.2 hab.le, right_mem_Icc.2 hab.le⟩,
      ⟨right_mem_Icc.2 hab.le, left_mem_Icc.2 hab.le⟩]
  have hI : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha hb
  have hmem {τ : ℝ} {K : Canon.Link} (hτ : τ ∈ Icc a b) (hK : S.toSlab.IsSliceAt τ K) (x) :
      x ∈ K.image ↔ (x, τ) ∈ S.carrier :=
    (Set.ext_iff.1 hK.1 x).symm.trans (and_iff_left (hI hτ))
  have hball : cylinderOver (openRoundDisc (c 0, c 1) r) ⊆ cylinderOver (roundDisc (c 0, c 1) r) :=
    fun x hx => LT.lt.le (α := ℝ) hx
  have hmiss : ∀ x ∈ M.image, x ∉ cylinderOver (roundDisc (c 0, c 1) r) := fun x hx hxc =>
    ht x ((HandlePieces.mem_cylinderOver_roundDisc hr).1 hxc) ((hmem hi.1 hM x).1 hx)
  have hsame : M.image \ cylinderOver (openRoundDisc (c 0, c 1) r) =
      M'.image \ cylinderOver (openRoundDisc (c 0, c 1) r) := by
    ext x
    refine and_congr_left fun hx => ?_
    rw [HandlePieces.mem_cylinderOver_openRoundDisc hr] at hx
    rw [hmem hi.1 hM, hmem hi.2 hM', h1 t hi.1 x hx, h1 d hi.2 x hx]
  obtain ⟨L', V', hL', hag, hlast⟩ := Canon.LinkCobordism.exists_drawing_addCircle hab hi.1 hi.2
    (centre := (c 0, c 1)) (radius := r) (fun τ hτ y hy => by
      have h' (σ) (hσ : σ ∈ Icc a b) : (y, σ) ∈ S.toSlab.carrier ↔ (y, a) ∈ S.carrier :=
        (and_iff_left (hI hσ)).trans (h1 σ hσ y fun hy' =>
          hy (hball ((HandlePieces.mem_cylinderOver_openRoundDisc hr).2 hy')))
      rw [h' τ hτ, h' a (left_mem_Icc.2 hab.le)]) V hM hM'
    (hM'.isGenericOver_univ hgen) (fun i s => hmiss _ (mem_iUnion.2 ⟨i, s, rfl⟩)) hsame hcirc hne
    (fun x hx => by_contra fun hx' => hmiss x (hsame.superset ⟨hx.1, hx'⟩).1 hx.2)
    fun x hx y hy e0 e1 => by
      have hP {z} (hz : z ∈ M'.image ∩ cylinderOver (roundDisc (c 0, c 1) r)) := hH (z, d)
        ⟨(hmem hi.2 hM' z).1 hz.1, hi.2, (HandlePieces.mem_cylinderOver_roundDisc hr).1 hz.2⟩
      have e2 : x 2 = y 2 := by
        refine (hP hx).trans (.trans ?_ (hP hy).symm)
        rw [show Diagram.vertProj x = Diagram.vertProj y by simp [Diagram.vertProj, e0, e1]]
      ext i
      fin_cases i
      exacts [e0, e1, e2]
  obtain ⟨e, g, heg⟩ := hL'.exists_reparam hM'
  have himg := hL'.1.symm.trans hM'.1
  refine ⟨V'.reparam (e := e) (h := g) fun i u => (heg i u).symm, ?_, fun s => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hag
    refine ⟨fun c hc => (h1 c hc).imp_right (.imp_right
      (Canon.LinkDiagram.Drawing.crossingPoint_reparam V' _ _).trans), h2, nofun, fun k => ?_,
        himg ▸ h5⟩
    obtain ⟨p, p', hp, hp', h6, h7⟩ := h4 k
    exact ⟨p, (e p'.1, (g p'.1).toFun p'.2), hp, congrArg e hp', h6, h7.trans (heg p'.1 p'.2)⟩
  · obtain ⟨u, rfl⟩ := (g (V'.freeCircle (Fin.last _)).1).surjective s
    have := hlast u
    simp only [Canon.Link.shadow, heg] at this ⊢
    exact this

end Published3.Links.CirclePieces
