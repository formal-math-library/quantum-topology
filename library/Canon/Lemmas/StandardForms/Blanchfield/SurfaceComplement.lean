/-
The complement of a surface in Euclidean 3-space and the complement of its image in the 3-sphere.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Knot.SeifertCut
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Knot.TubeTwist
import Canon.Lemmas.SingularHomology.LoopChain
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The complement of a surface in the sphere

Let `Φ` be a diffeomorphism of the 3-sphere, `F` a compact subset of `ℝ³` that contains the
carrier of `k`, and `Y` the part of the complement of `K = Φ k` off the image of `F`.  If the part
`U` of the complement of `k` off `F` is path connected, so is `Y`, and the map `U → Y` that adds
the point at infinity induces isomorphisms of fundamental groups and of first homology.

## Main results

* `StandardForms.Blanchfield.exists_cutOpen_map`: the map and its properties.
-/

open CategoryTheory AlgebraicTopology FundamentalGroup Set Metric Knot Topology
open scoped Manifold ContDiff

noncomputable section

namespace StandardForms.Blanchfield

/-- A map of path connected spaces that is bijective on fundamental groups is bijective on first
homology. -/
theorem bijective_homologyMap_one {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] (f : C(X, Y)) (x : X)
    (hf : Function.Bijective (FundamentalGroup.map f x)) :
    Function.Bijective
      (HomologicalComplex.homologyMap (singularChainMap ℤ f) 1).hom := by
  constructor
  · intro c d hcd
    obtain ⟨p, rfl⟩ := Hurewicz.loopClass_surjective (X := X) (coeffEquiv.{0} ℤ) x c
    obtain ⟨q, rfl⟩ := Hurewicz.loopClass_surjective (X := X) (coeffEquiv.{0} ℤ) x d
    have hcd' := ((Hurewicz.loopClass_map (coeffEquiv.{0} ℤ) f x p).symm.trans hcd).trans
      (Hurewicz.loopClass_map (coeffEquiv.{0} ℤ) f x q)
    rw [Hurewicz.loopClass_eq_iff] at hcd'
    have h1 : (Abelianization.map (FundamentalGroup.map f x))
        (Abelianization.of p.toMul) = (Abelianization.map (FundamentalGroup.map f x))
          (Abelianization.of q.toMul) := by
      rw [Abelianization.map_of, Abelianization.map_of]
      exact hcd'
    exact (Hurewicz.loopClass_eq_iff (coeffEquiv.{0} ℤ) x p.toMul q.toMul).2
      ((MulEquiv.ofBijective _ hf).abelianizationCongr.injective h1)
  · intro c
    obtain ⟨p, rfl⟩ := Hurewicz.loopClass_surjective (X := Y) (coeffEquiv.{0} ℤ) (f x) c
    obtain ⟨q, hq⟩ := hf.2 p.toMul
    refine ⟨Hurewicz.loopClass (coeffEquiv.{0} ℤ) x (Additive.ofMul q), ?_⟩
    exact (Hurewicz.loopClass_map (coeffEquiv.{0} ℤ) f x (Additive.ofMul q)).trans
      (congrArg _ (congrArg Additive.ofMul hq))

variable {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
  {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- **The complement of the surface in the sphere.** -/
theorem exists_cutOpen_map
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hK : ∀ s, Φ (stereoInv (k 0 s)) = K 0 s) (hF : IsCompact F) (hkF : k.carrier ⊆ F)
    (hU : IsPathConnected (cutOpen F k.carrier)) (Y : Set K.complement)
    (hY : ∀ x : K.complement, x ∈ Y ↔
      (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ (fun y => Φ (stereoInv y)) '' F) :
    ∃ jY : C(↥(cutOpen F k.carrier), Y),
      (∀ x, ((jY x : K.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        Φ (stereoInv ((x : ↥(k.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3)))) ∧
      IsOpen Y ∧ PathConnectedSpace Y ∧ LocallyPathConnectedSpace Y ∧
      (∀ u, Function.Bijective (FundamentalGroup.map jY u)) ∧
      Function.Bijective (HomologicalComplex.homologyMap (singularChainMap ℤ jY) 1).hom := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let e : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun y => Φ (stereoInv y)
  have hΦh : Continuous Φ := Φ.continuous
  have hec : Continuous e := hΦh.comp continuous_stereoInv
  have hemb : IsEmbedding e := Φ.toHomeomorph.isEmbedding.comp isEmbedding_stereoInv
  let A := e '' F
  have hA : IsClosed A := (hF.image hec).isClosed
  have hAY : ∀ x : K.complement, x ∈ Y ↔ (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ A := hY
  have hY' : Y = Subtype.val ⁻¹' Aᶜ := ext hAY
  have hKA : ∀ x, x ∉ A → x ∈ K.complement := fun x hx => by
    rw [Link.mem_complement]
    intro i s hs
    rw [Subsingleton.elim i 0, ← hK] at hs
    exact hx ⟨k 0 s, hkF (mem_iUnion.2 ⟨0, mem_range_self s⟩), hs⟩
  have hAC : ∀ y, e y ∈ A ↔ y ∈ F := fun y => hemb.injective.mem_set_image
  -- the two homeomorphisms
  let hA' : ↥Aᶜ ≃ₜ Y :=
    { toFun := fun x => ⟨⟨x, hKA x x.2⟩, (hAY _).2 x.2⟩
      invFun := fun y => ⟨(y : K.complement), (hAY _).1 y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let hU' : ↥(cutOpen F k.carrier) ≃ₜ ↥Fᶜ :=
    { toFun := fun x => ⟨((x : ↥(k.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3)), x.2⟩
      invFun := fun y => ⟨⟨y, fun hy => y.2 (hkF hy)⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let ι : C(↥Fᶜ, ↥Aᶜ) := ⟨fun y => ⟨e y, fun h => y.2 ((hAC _).1 h)⟩,
    (hec.comp continuous_subtype_val).subtype_mk _⟩
  -- connectedness: the chart is dense
  let p₀ := Φ spherePole
  have hj : IsOpenEmbedding fun y : EuclideanSpace ℝ (Fin 3) => Φ (-stereoInv y) :=
    Φ.toHomeomorph.isOpenEmbedding.comp
      ((Homeomorph.neg _).isOpenEmbedding.comp isOpenEmbedding_stereoInv)
  have h0 : -stereoInv 0 = spherePole := by
    apply Subtype.ext
    rw [coe_neg_sphere, stereoInv_zero]
    ext i
    fin_cases i <;> simp [spherePole]
  have hN : range e = {Φ (-stereoInv 0)}ᶜ := by
    rw [h0, show e = (⇑Φ) ∘ stereoInv from rfl, range_comp, range_stereoInv_eq_compl_pole]
    exact (image_compl_eq Φ.toEquiv.bijective).trans (congrArg _ image_singleton)
  have hUF : IsPathConnected (Fᶜ : Set (EuclideanSpace ℝ (Fin 3))) := by
    have := isPathConnected_iff_pathConnectedSpace.1 hU
    exact isPathConnected_iff_pathConnectedSpace.2
      (hU'.surjective.pathConnectedSpace hU'.continuous)
  have hloc : LocallyPathConnectedSpace ↥(Aᶜ) := by
    have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
    exact hA.isOpen_compl.locallyPathConnectedSpace
  have hdense : closure (e '' Fᶜ) ⊇ Aᶜ := by
    intro x hx
    by_cases hxe : x ∈ range e
    · obtain ⟨y, rfl⟩ := hxe
      exact subset_closure (mem_image_of_mem e fun hy => hx (mem_image_of_mem e hy))
    · rw [hN, mem_compl_iff, not_not, mem_singleton_iff] at hxe
      subst hxe
      refine mem_closure_iff.2 fun o ho hxo => ?_
      obtain ⟨δ, hδ, hδo⟩ := Metric.isOpen_iff.1 ((ho.inter hA.isOpen_compl).preimage hj.continuous)
        0 ⟨hxo, hx⟩
      obtain ⟨z, hzn, hz⟩ : ∃ z : EuclideanSpace ℝ (Fin 3), ‖z‖ = δ / 2 ∧ z ≠ 0 :=
        ⟨EuclideanSpace.single 0 (δ / 2), by simp [abs_of_pos hδ],
          fun h => by simpa [hδ.ne'] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h⟩
      obtain ⟨hzo, hzA⟩ := hδo (mem_ball_zero_iff.2 (by rw [hzn]; linarith))
      have hz' : Φ (-stereoInv z) ∈ range e := by
        rw [hN]
        exact fun h => hz (hj.injective h)
      obtain ⟨y, hy⟩ := hz'
      exact ⟨_, hzo, y, fun hyF => hzA ⟨y, hyF, hy⟩, hy⟩
  have hpc : PathConnectedSpace ↥Aᶜ := by
    have hpre : IsPreconnected Aᶜ :=
      (hUF.isConnected.isPreconnected.image e hec.continuousOn).subset_closure
        (image_subset_iff.2 fun y hy h => hy ((hAC y).1 h)) hdense
    have hne : (Aᶜ).Nonempty := by
      obtain ⟨y, hy⟩ := hUF.nonempty
      exact ⟨e y, fun h => hy ((hAC y).1 h)⟩
    have : ConnectedSpace ↥Aᶜ := isConnected_iff_connectedSpace.1 ⟨hne, hpre⟩
    exact pathConnectedSpace_iff_connectedSpace.2 this
  let jY : C(↥(cutOpen F k.carrier), Y) :=
    (hA' : C(↥Aᶜ, Y)).comp (ι.comp (hU' : C(↥(cutOpen F k.carrier), ↥Fᶜ)))
  have hπ : ∀ u, Function.Bijective (FundamentalGroup.map jY u) := fun u => by
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    have h1 := FundamentalGroup.map_bijective_of_range_eq_compl_singleton hemb hj hN hA
      (fun h => by
        obtain ⟨y, -, hy⟩ := h
        exact (hN ▸ mem_range_self y : e y ∈ ({Φ (-stereoInv 0)}ᶜ : Set _)) hy)
      hAC ι (fun _ => rfl) (hU' u)
    have h3 := (map_homeomorph_bijective hA' (ι (hU' u))).comp
      (h1.comp (map_homeomorph_bijective hU' u))
    convert h3 using 1
    funext g
    simp only [jY, Function.comp_apply, FundamentalGroup.map_comp_apply]
    rfl
  have := isPathConnected_iff_pathConnectedSpace.1 hU
  have hYpc : PathConnectedSpace Y := hA'.surjective.pathConnectedSpace hA'.continuous
  obtain ⟨u⟩ := (inferInstance : Nonempty ↥(cutOpen F k.carrier))
  refine ⟨jY, fun x => rfl, hY' ▸ hA.isOpen_compl.preimage continuous_subtype_val, hYpc, ?_, hπ,
    bijective_homologyMap_one jY u (hπ u)⟩
  exact hA'.symm.isOpenEmbedding.locallyPathConnectedSpace

end StandardForms.Blanchfield
