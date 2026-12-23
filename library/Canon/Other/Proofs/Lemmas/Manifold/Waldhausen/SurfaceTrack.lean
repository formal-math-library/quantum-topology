import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.ComponentInduction
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveCentraliser
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.SphereRecognition
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HomTwoCard
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ClosedSurfaceIsotopy
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# Isotopies of closed surfaces along given path classes

A homotopy of the identity gives each point the class of its track, and these classes commute
with the paths of the space. On a closed oriented surface without sphere components every such
family of classes from the identity to a homeomorphism is the family of tracks of an isotopy: by
Baer the map is isotopic to the identity, what is left is a central class, so it is trivial
unless the component is a torus, and there it is the track of a rotation.

## Main definitions

* `Canon.IsNaturalFamily`: classes of paths from the points to their images that commute with
  paths.

## Main results

* `Canon.IsNaturalFamily.exists_isotopy`
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Canon

section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The class `η y` of paths from `y` to `f y` carries each path to its image. -/
def IsNaturalFamily (f : C(X, X)) (η : ∀ y, Path.Homotopic.Quotient y (f y)) : Prop :=
  ∀ y z (γ : Path.Homotopic.Quotient y z), γ.trans (η z) = (η y).trans (γ.map f)

/-- The tracks of a homotopy of the identity form a natural family. -/
theorem isNaturalFamily_evalAt {f : C(X, X)}
    (H : ContinuousMap.Homotopy (ContinuousMap.id X) f) :
    IsNaturalFamily f fun y => Path.Homotopic.Quotient.mk (H.evalAt y) := by
  intro y z γ
  induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
  exact Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt H p)

/-- Natural families for one map that agree at a point of a path connected space agree. -/
theorem IsNaturalFamily.eq_of_apply_eq [PathConnectedSpace X] {f : C(X, X)}
    {η η' : ∀ y, Path.Homotopic.Quotient y (f y)} (hη : IsNaturalFamily f η)
    (hη' : IsNaturalFamily f η') {x : X}
    (h : η x = η' x) : η = η' := by
  funext y
  let γ := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y)
  have h' : γ.trans (η y) = γ.trans (η' y) := by rw [hη x y γ, hη' x y γ, h]
  simpa [← Path.Homotopic.Quotient.trans_assoc] using congrArg (fun q => γ.symm.trans q) h'

/-- A homotopy of the map moves a natural family. -/
theorem IsNaturalFamily.trans_homotopy {f f' : C(X, X)} {η : ∀ y, Path.Homotopic.Quotient y (f y)}
    (hη : IsNaturalFamily f η) (H : ContinuousMap.Homotopy f f') :
    IsNaturalFamily f' fun y => (η y).trans (Path.Homotopic.Quotient.mk (H.evalAt y)) := by
  intro y z γ
  show γ.trans ((η z).trans _) = ((η y).trans _).trans _
  rw [← Path.Homotopic.Quotient.trans_assoc, hη y z γ, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_assoc]
  congr 1
  induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
  exact Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt H p)

/-- At a point, the quotient of two natural families for one map is central. -/
theorem IsNaturalFamily.trans_symm_comm {f : C(X, X)}
    {η η' : ∀ y, Path.Homotopic.Quotient y (f y)} (hη : IsNaturalFamily f η)
    (hη' : IsNaturalFamily f η') {x : X} (a : Path.Homotopic.Quotient x x) :
    a.trans ((η x).trans (η' x).symm) = ((η x).trans (η' x).symm).trans a := by
  have h : a = ((η' x).trans (a.map f)).trans (η' x).symm := by
    rw [← hη' x x a, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  conv_rhs => rw [h]
  rw [← Path.Homotopic.Quotient.trans_assoc, hη x x a]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (η' x).symm, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- Concatenated homotopies of bijections consist of bijections. -/
theorem bijective_trans_apply {f f' f'' : C(X, Y)} {H : ContinuousMap.Homotopy f f'}
    {H' : ContinuousMap.Homotopy f' f''} (hH : ∀ t, Bijective fun y => H (t, y))
    (hH' : ∀ t, Bijective fun y => H' (t, y)) (t : I) :
    Bijective fun y => (H.trans H') (t, y) := by
  simp only [ContinuousMap.Homotopy.trans_apply]
  split_ifs with h
  · exact hH ⟨_, (unitInterval.mul_pos_mem_iff two_pos).2 ⟨t.2.1, h⟩⟩
  · exact hH' ⟨_, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.2.2⟩⟩

/-- In a topological group every loop is the track of a motion by translations. -/
theorem exists_translation_homotopy [Group X] [IsTopologicalGroup X] {x : X} (l : Path x x) :
    ∃ R : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.id X),
      (∀ t, Bijective fun y => R (t, y)) ∧ R.evalAt x = l := by
  refine ⟨⟨⟨fun p => l p.1 * x⁻¹ * p.2, by fun_prop⟩, fun y => by simp, fun y => by simp⟩,
    fun t => (Equiv.mulLeft (l t * x⁻¹)).bijective, ?_⟩
  ext t
  exact inv_mul_cancel_right (l t) x

/-- In a space homeomorphic to a topological group every loop is the track of an isotopy of the
identity to itself. -/
theorem exists_loop_homotopy [Group Y] [IsTopologicalGroup Y] (e : X ≃ₜ Y) {x : X}
    (l : Path x x) :
    ∃ R : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.id X),
      (∀ t, Bijective fun y => R (t, y)) ∧ R.evalAt x = l := by
  obtain ⟨R, hR, hRl⟩ := exists_translation_homotopy (l.map e.continuous)
  refine ⟨⟨⟨fun p => e.symm (R (p.1, e p.2)), by fun_prop⟩, fun y => by simp, fun y => by simp⟩,
    fun t => (e.symm.bijective.comp (hR t)).comp e.bijective, ?_⟩
  ext t
  show e.symm (R (t, e x)) = l t
  rw [show R (t, e x) = e (l t) from DFunLike.congr_fun hRl t, e.symm_apply_apply]

end

variable {C : ClosedOrientedManifold 2}

/-- A connected closed oriented surface other than the sphere is a torus or has a fundamental
group that is not abelian. -/
theorem nonempty_torus_or_exists_not_commute [ConnectedSpace C.carrier]
    (hs : IsEmpty (C.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (x : C.carrier) :
    Nonempty (C.carrier ≃ₜ Torus) ∨ ∃ a b : FundamentalGroup C.carrier x, ¬Commute a b := by
  obtain ⟨g, e, -⟩ := StandardSurface.exists_diffeomorph_standardSurface C
  have hcard : homTwoCard C.carrier = 2 ^ (2 * g) :=
    (homTwoCard_congr e.toHomeomorph).trans (StandardSurface.homTwoCard_surface g)
  match g, e, hcard with
  | 0, _, hcard =>
    obtain ⟨Φ⟩ := nonempty_homeomorph_sphere_of_homTwoCard_eq_one
      (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
        manifoldInterior_eq_univ_of_chartedSpace)
      (manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace)
      (by simpa using hcard)
    exact hs.elim Φ
  | 1, e, _ =>
    obtain ⟨e'⟩ := exists_diffeomorph_surface_one
    exact .inl ⟨e.toHomeomorph.trans e'.symm.toHomeomorph⟩
  | g + 2, _, hcard =>
    exact .inr (exists_not_commute_of_four_lt_homTwoCard C.orientation (by
      rw [hcard]
      calc 4 < 2 ^ 4 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)) x)

/-- By Baer a homeomorphism of a connected closed oriented surface other than the sphere with a
natural family is the end of an isotopy of the identity. -/
theorem IsNaturalFamily.exists_homotopy_bijective [ConnectedSpace C.carrier]
    (hs : IsEmpty (C.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {f : C.carrier ≃ₜ C.carrier}
    {η : ∀ y, Path.Homotopic.Quotient y ((f : C(C.carrier, C.carrier)) y)}
    (hη : IsNaturalFamily (f : C(C.carrier, C.carrier)) η) :
    ∃ K : ContinuousMap.Homotopy (ContinuousMap.id C.carrier) (f : C(C.carrier, C.carrier)),
      ∀ t, Bijective fun y => K (t, y) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) C.carrier
  have : PathConnectedSpace C.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x⟩ : Nonempty C.carrier := inferInstance
  have hπ : Nontrivial (FundamentalGroup C.carrier x) :=
      not_subsingleton_iff_nontrivial.1 fun h => by
    have : Subsingleton (FundamentalGroup C.carrier x →* Multiplicative (ZMod 2)) :=
      ⟨fun u v => MonoidHom.ext fun a => by rw [Subsingleton.elim a 1, map_one, map_one]⟩
    obtain ⟨Φ⟩ := nonempty_homeomorph_sphere_of_homTwoCard_eq_one
      (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
        manifoldInterior_eq_univ_of_chartedSpace)
      (manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace)
      ((homTwoCard_eq x).trans Nat.card_unique)
    exact hs.false Φ
  obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective (η x).symm
  have hiso := isIsotopicToIdRel_of_inner C.orientation hπ (f := f) q fun a => by
    show (Path.Homotopic.Quotient.mk q).symm.trans (Path.Homotopic.Quotient.trans
      (Path.Homotopic.Quotient.map a (f : C(C.carrier, C.carrier)))
        (Path.Homotopic.Quotient.mk q)) = a
    rw [hq, ← Path.Homotopic.Quotient.trans_assoc]
    have hsymm : ((η x).symm).symm = η x := by
      induction η x using Path.Homotopic.Quotient.ind with
      | mk p => exact congrArg Path.Homotopic.Quotient.mk p.symm_symm
    rw [hsymm, ← hη x x a, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  obtain ⟨K, hK, -⟩ := hiso.exists_homotopy
  exact ⟨K, hK⟩

/-- On a connected closed oriented surface other than the sphere every natural family is the
family of the tracks of an isotopy of the identity. -/
theorem IsNaturalFamily.exists_isotopy_of_connected [ConnectedSpace C.carrier]
    (hs : IsEmpty (C.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {f : C.carrier ≃ₜ C.carrier}
    {η : ∀ y, Path.Homotopic.Quotient y ((f : C(C.carrier, C.carrier)) y)}
    (hη : IsNaturalFamily (f : C(C.carrier, C.carrier)) η) :
    ∃ K : ContinuousMap.Homotopy (ContinuousMap.id C.carrier) (f : C(C.carrier, C.carrier)),
      (∀ t, Bijective fun y => K (t, y)) ∧
        ∀ y, Path.Homotopic.Quotient.mk (K.evalAt y) = η y := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) C.carrier
  have : PathConnectedSpace C.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨K, hK⟩ := hη.exists_homotopy_bijective hs
  have hK' := isNaturalFamily_evalAt K
  obtain ⟨x⟩ : Nonempty C.carrier := inferInstance
  let z : Path.Homotopic.Quotient x x :=
    (η x).trans (Path.Homotopic.Quotient.mk (K.evalAt x)).symm
  have hz : z.trans (Path.Homotopic.Quotient.mk (K.evalAt x)) = η x := by simp [z]
  rcases nonempty_torus_or_exists_not_commute hs x with ⟨⟨e⟩⟩ | hna
  · obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective z
    obtain ⟨R, hR, hRl⟩ := exists_loop_homotopy e l
    refine ⟨R.trans K, bijective_trans_apply hR hK, fun y => ?_⟩
    refine congrFun ((isNaturalFamily_evalAt (R.trans K)).eq_of_apply_eq hη (x := x) ?_) y
    rw [← hz, ← hl, ← hRl]
    refine (congrArg Path.Homotopic.Quotient.mk ?_).trans (Path.Homotopic.Quotient.mk_trans _ _)
    ext t
    show (R.trans K) (t, x) = _
    rw [ContinuousMap.Homotopy.trans_apply]
    erw [Path.trans_apply]
    split_ifs <;> rfl
  · have hcent : ∀ a : FundamentalGroup C.carrier x,
        @Commute (FundamentalGroup C.carrier x) _ z a := fun a => by
      rw [commute_iff_eq]
      show Path.Homotopic.Quotient.trans a z = Path.Homotopic.Quotient.trans z a
      exact hη.trans_symm_comm hK' a
    have hz1 : z = Path.Homotopic.Quotient.refl x := eq_one_of_forall_commute hna hcent
    refine ⟨K, hK, fun y => congrFun (hK'.eq_of_apply_eq hη (x := x) ?_) y⟩
    rw [← hz, hz1, Path.Homotopic.Quotient.refl_trans]

/-- On a closed oriented surface without sphere components every natural family is the family of
the tracks of an isotopy of the identity. -/
theorem IsNaturalFamily.exists_isotopy
    (hs : ∀ x : C.carrier,
      IsEmpty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {f : C.carrier ≃ₜ C.carrier}
    {η : ∀ y, Path.Homotopic.Quotient y ((f : C(C.carrier, C.carrier)) y)}
    (hη : IsNaturalFamily (f : C(C.carrier, C.carrier)) η) :
    ∃ K : ContinuousMap.Homotopy (ContinuousMap.id C.carrier) (f : C(C.carrier, C.carrier)),
      (∀ t, Bijective fun y => K (t, y)) ∧
        ∀ y, Path.Homotopic.Quotient.mk (K.evalAt y) = η y := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) C.carrier
  let π : C.carrier → ConnectedComponents C.carrier := ConnectedComponents.mk
  have hπ : ∀ x, π ⁻¹' {π x} = connectedComponent x := fun x =>
    connectedComponents_preimage_singleton
  have hπc : ∀ c, IsClopen (π ⁻¹' {c}) := fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [hπ]
    exact ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  let U : ConnectedComponents C.carrier → TopologicalSpace.Opens C.carrier := fun c =>
    ⟨π ⁻¹' {c}, (hπc c).isOpen⟩
  have hfπ : ∀ y, π (f y) = π y := fun y => by
    obtain ⟨p⟩ : Nonempty (Path y (f y)) := Nonempty.map Quotient.out ⟨η y⟩
    exact ConnectedComponents.coe_eq_coe'.2
      ((isPreconnected_range p.continuous).subset_connectedComponent ⟨0, p.source⟩ ⟨1, p.target⟩)
  have hpiece : ∀ c, ∃ G : C(I × U c, C.carrier), (∀ y, G (0, y) = (y : C.carrier)) ∧
      (∀ y, G (1, y) = f y) ∧ (∀ t, BijOn (fun y => G (t, y)) univ (U c)) ∧
      ∀ (y : U c) (p : Path (y : C.carrier) (f y)), (∀ t, p t = G (t, y)) →
        Path.Homotopic.Quotient.mk p = η y := fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    let V := C.part (U (π x)) (hπc _).isClosed
    have hV : ConnectedSpace V.carrier := by
      refine isConnected_iff_connectedSpace.1 ?_
      show IsConnected (π ⁻¹' {π x})
      rw [hπ]
      exact isConnected_connectedComponent
    have hsV : IsEmpty (V.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      ⟨fun e => (hs x).false ((Homeomorph.setCongr (hπ x).symm).trans e)⟩
    let fV : V.carrier ≃ₜ V.carrier :=
      f.subtype (p := fun y => y ∈ U (π x)) (q := fun y => y ∈ U (π x)) fun y =>
        (Eq.congr_left (hfπ y)).symm
    let ι : C(V.carrier, C.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
    have hι : IsClopen (range ι) := (Subtype.range_coe (s := π ⁻¹' {π x})).symm ▸ hπc (π x)
    choose ξ hξ using fun y : V.carrier =>
      (bijective_quotient_map_of_isClopen_range (j := ι) IsEmbedding.subtypeVal hι y (fV y)).2
        (η y.1)
    have hnat : IsNaturalFamily (fV : C(V.carrier, V.carrier)) ξ := fun a b γ => by
      refine (bijective_quotient_map_of_isClopen_range (j := ι) IsEmbedding.subtypeVal hι a
        (fV b)).1 ?_
      show (γ.trans (ξ b)).map ι =
        ((ξ a).trans (γ.map (fV : C(V.carrier, V.carrier)))).map ι
      obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
      obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective (ξ b)
      obtain ⟨r, hr⟩ := Path.Homotopic.Quotient.mk_surjective (ξ a)
      have h := hη a.1 b.1 ((Path.Homotopic.Quotient.mk p).map ι)
      rw [← hξ, ← hξ, ← hq, ← hr] at h
      rw [← hq, ← hr]
      show Path.Homotopic.Quotient.mk ((p.trans q).map ι.continuous) =
        Path.Homotopic.Quotient.mk ((r.trans (p.map fV.continuous)).map ι.continuous)
      rw [Path.map_trans, Path.map_trans]
      exact h
    obtain ⟨K, hK, hKη⟩ := hnat.exists_isotopy_of_connected hsV
    refine ⟨ι.comp K.toContinuousMap, fun y => congrArg ι (K.apply_zero y),
      fun y => congrArg ι (K.apply_one y), fun t => ⟨fun y _ => (K (t, y)).2,
        fun a _ b _ h => (hK t).1 (Subtype.ext h), fun z hz => ?_⟩, fun y p hp => ?_⟩
    · obtain ⟨w, hw⟩ := (hK t).2 ⟨z, hz⟩
      exact ⟨w, trivial, congrArg Subtype.val hw⟩
    · rw [← hξ y, ← hKη y]
      exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hp))
  choose G hG0 hG1 hGb hGη using hpiece
  let k : I × C.carrier → C.carrier := fun p => G (π p.2) (p.1, ⟨p.2, rfl⟩)
  have hk : ∀ c t y (h : π y = c), k (t, y) = G c (t, ⟨y, h⟩) := by
    rintro _ t y rfl
    rfl
  have hkc : Continuous k := continuous_iff_continuousAt.2 fun p => by
    refine ContinuousOn.continuousAt (s := {q | π q.2 = π p.2}) ?_
      (((hπc _).isOpen.preimage continuous_snd).mem_nhds rfl)
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((map_continuous (G (π p.2))).comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk fun q => q.2))).congr
      fun q => (hk _ q.1.1 q.1.2 q.2).symm
  let K : ContinuousMap.Homotopy (ContinuousMap.id C.carrier) (f : C(C.carrier, C.carrier)) :=
    ⟨⟨k, hkc⟩, fun y => hG0 _ _, fun y => hG1 _ _⟩
  refine ⟨K, fun t => ⟨fun a b h => ?_, fun z => ?_⟩, fun y => hGη _ ⟨y, rfl⟩ _ fun _ => rfl⟩
  · have hab : π a = π b := ((hGb _ t).1 (x := ⟨a, rfl⟩) trivial).symm.trans
      ((congrArg π h).trans ((hGb _ t).1 (x := ⟨b, rfl⟩) trivial))
    have := (hGb (π b) t).2.1 (x₁ := ⟨a, hab⟩) trivial (x₂ := ⟨b, rfl⟩) trivial
      ((hk _ t a hab).symm.trans h)
    exact congrArg Subtype.val this
  · obtain ⟨⟨w, hw⟩, -, hwz⟩ := (hGb (π z) t).2.2 (show z ∈ U (π z) from rfl)
    exact ⟨w, (hk _ t w hw).trans hwz⟩

end Canon
