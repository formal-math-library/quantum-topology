/-
The map of the mirror group of a space into the group of its double extended by the flip.
-/
import Canon.Lemmas.FundamentalGroup.Peripheral
import Canon.Lemmas.LowDimensionalTopology.Mirror.Group
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.FlipSplitting
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.Potential

/-!
# The map of the mirror group into the flipped double

The mirror group of chosen points of a seam maps into the group of the double extended by the
flip, each mirror to its crossing times the flip.  A potential on the space lifts to the double by
the copies; its values on paths in one copy, and on paths in the collar, are computed here.

## Main definitions

* `LowDimensionalTopology.Doubling.seamGroups`: the groups of chosen points of the seam.
* `LowDimensionalTopology.Doubling.flipMap`: the homomorphism into the extended group.
* `LowDimensionalTopology.Doubling.liftPotential`, `LowDimensionalTopology.Doubling.twist`.

## Main results

* `LowDimensionalTopology.Doubling.conjValue_liftPotential_of_side`: the values in one copy.
* `LowDimensionalTopology.Doubling.IsFlipCut.conjValue_collar`: the values in the collar.
-/

noncomputable section

open Set Function Topology
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Doubling

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M] (D : Doubling X M) {a₀ : D.seam}

section

variable {ι : Type*} (a : ι → D.seam) (γ : ∀ j, Path (a j : X) (a₀ : X))

/-- The groups of chosen points of the seam along paths to the base point. -/
abbrev seamGroups : ι → Subgroup (FundamentalGroup X (a₀ : X)) :=
  fun j => FundamentalGroup.peripheralSubgroupB D.seam (a j) (γ j)

/-- The crossing of a chosen point times the flip. -/
def reflectionElem (j : ι) : D.FlipGroup a₀ :=
  SemidirectProduct.inl (D.crossing a₀ (a := a j) ((qmk (γ j)).symm.map (D.copy false))) *
    D.flipElem a₀

/-- The copy of the group of a chosen point commutes with its reflection. -/
theorem commute_reflectionElem (j : ι) {g : FundamentalGroup X (a₀ : X)}
    (hg : g ∈ D.seamGroups a γ j) :
    Commute (SemidirectProduct.inl (FundamentalGroup.map (D.copy false) a₀ g) : D.FlipGroup a₀)
      (D.reflectionElem a γ j) := by
  obtain ⟨l, rfl⟩ := (FundamentalGroup.mem_peripheralSubgroup_iff_exists_loop _ _ _ _).1 hg
  set c := D.crossing a₀ (a := a j) ((qmk (γ j)).symm.map (D.copy false)) with hc
  set g' := FundamentalGroup.map (D.copy false) a₀ (FundamentalGroup.fromPath
    (qmk ((γ j).symm.trans ((l.map continuous_subtype_val).trans (γ j))))) with hg'
  have h := D.crossing_trans_loop a₀ g' (a := a j) ((qmk (γ j)).symm.map (D.copy false))
  have hp : g'.toPath.trans ((qmk (γ j)).symm.map (D.copy false)) =
      ((qmk (γ j)).symm.trans (qmk (l.map continuous_subtype_val))).map (D.copy false) := by
    show Path.Homotopic.Quotient.trans
      ((qmk ((γ j).symm.trans ((l.map continuous_subtype_val).trans (γ j)))).map (D.copy false))
        ((qmk (γ j)).symm.map (D.copy false)) = _
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      map_trans_quotient, map_symm_quotient, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
  rw [hp, D.crossing_map_seam, ← hc] at h
  have h' : g' * c = c * D.flipHom a₀ g' := by
    conv_lhs => rw [h]
    group
  show SemidirectProduct.inl g' * (SemidirectProduct.inl c * D.flipElem a₀) =
    SemidirectProduct.inl c * D.flipElem a₀ * SemidirectProduct.inl g'
  rw [mul_assoc _ (D.flipElem a₀) _, D.flipElem_mul_inl, ← mul_assoc, ← mul_assoc, ← map_mul,
    ← map_mul, h']

/-- The homomorphism of the mirror group into the group of the double extended by the flip. -/
def flipMap : MirrorGroup (D.seamGroups a γ) →* D.FlipGroup a₀ :=
  MirrorGroup.lift (SemidirectProduct.inl.comp (FundamentalGroup.map (D.copy false) (a₀ : X)))
    (D.reflectionElem a γ) (fun _ => D.inl_crossing_flipElem_sq a₀ _)
    fun j _ hg => D.commute_reflectionElem a γ j hg

/-- It is the copy on the group. -/
@[simp] theorem flipMap_incl (g : FundamentalGroup X (a₀ : X)) :
    D.flipMap a γ (MirrorGroup.incl _ g) =
      SemidirectProduct.inl (FundamentalGroup.map (D.copy false) (a₀ : X) g) :=
  MirrorGroup.lift_incl ..

/-- It sends a mirror to its reflection. -/
@[simp] theorem flipMap_mirror (j : ι) :
    D.flipMap a γ (MirrorGroup.mirror _ j) = D.reflectionElem a γ j :=
  MirrorGroup.lift_mirror ..

/-- It keeps the parity. -/
theorem rightHom_flipMap (x : MirrorGroup (D.seamGroups a γ)) :
    SemidirectProduct.rightHom (D.flipMap a γ x) = MirrorGroup.parity _ x := by
  have h : SemidirectProduct.rightHom.comp (D.flipMap a γ) = MirrorGroup.parity _ :=
    MirrorGroup.hom_ext (by ext g; simp) fun j => by simp [reflectionElem, flipElem]
  exact DFunLike.congr_fun h x

end

/-- The potential on the double: in each copy the copy of the given one. -/
def liftPotential (Q : ∀ x : X, Quotient (a₀ : X) x) (z : M) : Quotient (D.base a₀) z :=
  ((Q (D.fold z)).map (D.copy (D.side z))).cast (D.copy_seam a₀.2 false _) (D.copy_side z).symm

/-- The potential at a point of a given copy. -/
theorem liftPotential_of_side (Q : ∀ x : X, Quotient (a₀ : X) x) {z : M} {b : Bool}
    (h : D.side z = b) :
    D.liftPotential Q z = ((Q (D.fold z)).map (D.copy b)).cast (D.copy_seam a₀.2 false b)
      (h ▸ D.copy_side z).symm := by
  subst h
  rfl

/-- The value of a path in one copy. -/
theorem conjValue_liftPotential_of_side (Q : ∀ x : X, Quotient (a₀ : X) x) {y z : M} (b : Bool)
    (p : Path y z) (hy : D.side y = b) (hz : D.side z = b)
    (hp : ∀ t, D.copy b (D.fold (p t)) = p t) :
    conjValue (D.liftPotential Q) y z p =
      bif b then D.flipHom a₀ (FundamentalGroup.map (D.copy false) a₀
          (conjValue Q _ _ (p.map D.fold.continuous)))
      else FundamentalGroup.map (D.copy false) a₀ (conjValue Q _ _ (p.map D.fold.continuous)) := by
  obtain ⟨A, hA⟩ := Path.Homotopic.Quotient.mk_surjective (Q (D.fold y))
  obtain ⟨B, hB⟩ := Path.Homotopic.Quotient.mk_surjective (Q (D.fold z))
  have hb : ∀ w, D.side w = b → D.copy b (D.fold w) = w := fun w h => h ▸ D.copy_side w
  let L : Path (D.base a₀) (D.base a₀) :=
    ((A.map (D.copy b).continuous).cast (D.copy_seam a₀.2 false b) (hb y hy).symm).trans
      (p.trans ((B.map (D.copy b).continuous).cast
        (D.copy_seam a₀.2 false b) (hb z hz).symm).symm)
  have hL : conjValue (D.liftPotential Q) y z p = (FundamentalGroup.fromPath (qmk L))⁻¹ := by
    refine congrArg (fun q => (FundamentalGroup.fromPath q)⁻¹) ?_
    rw [D.liftPotential_of_side Q hy, D.liftPotential_of_side Q hz, ← hA, ← hB]
    simp only [L, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_map]
  cases b
  · rw [hL]
    simp only [cond_false, conjValue, map_inv]
    refine congrArg (·⁻¹) ?_
    rw [← hA, ← hB]
    simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm]
    show qmk L = (qmk _).map (D.copy false)
    rw [← Path.Homotopic.Quotient.mk_map]
    refine congrArg qmk (Path.ext (funext fun t => ?_))
    simp only [L, Path.trans_apply, Path.symm_apply, Path.cast_coe, Path.map_coe, comp_apply]
    split_ifs <;> first | rfl | exact (hp _).symm
  · rw [hL]
    simp only [cond_true, conjValue, map_inv]
    refine congrArg (·⁻¹) ?_
    rw [← hA, ← hB]
    simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm]
    refine (Eq.trans ?_ (D.toPath_flipHom a₀ _).symm)
    show qmk L = D.flipTo a₀ (a := a₀) ((qmk _).map (D.copy false))
    simp only [flipTo, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    refine congrArg qmk (Path.ext (funext fun t => ?_))
    simp only [L, Path.trans_apply, Path.symm_apply, Path.cast_coe, Path.map_coe, comp_apply]
    split_ifs
    · exact (D.flip_copy false _).symm
    · exact (hp _).symm.trans (D.flip_copy false _).symm
    · exact (D.flip_copy false _).symm

/-- The crossing that turns the copy of a class to the seam into its other copy. -/
def twist (b : Bool) {e : D.seam} (L : Quotient (a₀ : X) (e : X)) :
    FundamentalGroup M (D.base a₀) :=
  bif b then D.crossing a₀ (a := e) (L.map (D.copy false)) else 1

/-- A copy of a class to the seam is the first copy after its twist. -/
theorem map_copy_eq_twist (b : Bool) {e : D.seam} (L : Quotient (a₀ : X) (e : X)) :
    (L.map (D.copy b)).cast (D.copy_seam a₀.2 false b) (D.copy_seam e.2 false b) =
      (D.twist b L).toPath.trans (L.map (D.copy false)) := by
  cases b
  · exact (Path.Homotopic.Quotient.cast_rfl_rfl _).trans
      (Path.Homotopic.Quotient.refl_trans _).symm
  · show _ = ((D.flipTo a₀ (a := e) (L.map (D.copy false))).trans
      (L.map (D.copy false)).symm).trans (L.map (D.copy false))
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
    induction L using Path.Homotopic.Quotient.ind with | mk L => ?_
    simp only [flipTo, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg qmk (Path.ext (funext fun t => (D.flip_copy false (L t)).symm))

/-- A path out of a set and back, the ends of the set renamed. -/
private theorem cancel_out {x w w' s s' v v' : M} (hs : s = w) (hs' : s' = w')
    (A : Quotient x w) (E : Quotient w w') (A' : Quotient x w') (o : Quotient s v)
    (o' : Quotient s' v') (G : Quotient v v') (h : o.trans G = (E.cast hs hs').trans o') :
    ((A.cast rfl hs).trans o).trans (G.trans ((A'.cast rfl hs').trans o').symm) =
      A.trans (E.trans A'.symm) := by
  subst hs hs'
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl] at h ⊢
  rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc o, h,
    Canon.quotient_trans_symm, Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc o', Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

variable {D} {C : Canon.TwoSidedCut M} (hC : D.IsFlipCut a₀ C)

include hC

/-- The folded value of a path in the collar. -/
theorem IsFlipCut.conjValue_fold_collar (Q : ∀ x : X, Quotient (a₀ : X) x) {s s' : C.surface}
    {u u' : ℝ} (L : Quotient (a₀ : X) (hC.seamMap s : X))
    (L' : Quotient (a₀ : X) (hC.seamMap s' : X))
    (hL : Q (D.fold (C.collar (s, u))) = L.trans (qmk (hC.foldPath s u)))
    (hL' : Q (D.fold (C.collar (s', u'))) = L'.trans (qmk (hC.foldPath s' u')))
    (Γ : Path (s, u) (s', u')) :
    conjValue Q _ _ ((Γ.map C.isOpenEmbedding.continuous).map D.fold.continuous) =
      (FundamentalGroup.fromPath (L.trans ((qmk (((Γ.map continuous_fst).map
        hC.seamMap.continuous).map continuous_subtype_val)).trans L'.symm)))⁻¹ := by
  refine congrArg (fun q => (FundamentalGroup.fromPath q)⁻¹) ?_
  rw [hL, hL', Path.Homotopic.Quotient.trans_assoc L,
    ← Path.Homotopic.Quotient.trans_assoc (qmk (hC.foldPath s u)), hC.foldPath_trans Γ,
    Canon.quotient_trans_symm, Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc (qmk (hC.foldPath s' u')),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

/-- The value of a path in the collar. -/
theorem IsFlipCut.conjValue_collar [T2Space M] (Q : ∀ x : X, Quotient (a₀ : X) x)
    {s s' : C.surface} {u u' : ℝ} (L : Quotient (a₀ : X) (hC.seamMap s : X))
    (L' : Quotient (a₀ : X) (hC.seamMap s' : X))
    (hL : Q (D.fold (C.collar (s, u))) = L.trans (qmk (hC.foldPath s u)))
    (hL' : Q (D.fold (C.collar (s', u'))) = L'.trans (qmk (hC.foldPath s' u')))
    (Γ : Path (s, u) (s', u')) :
    conjValue (D.liftPotential Q) _ _ (Γ.map C.isOpenEmbedding.continuous) =
      (D.twist (D.side (C.collar (s, u))) L)⁻¹ *
          FundamentalGroup.map (D.copy false) a₀
            (conjValue Q _ _ ((Γ.map C.isOpenEmbedding.continuous).map D.fold.continuous)) *
        D.twist (D.side (C.collar (s', u'))) L' := by
  have hW : ∀ (r : C.surface) (w : ℝ) (K : Quotient (a₀ : X) (hC.seamMap r : X)),
      Q (D.fold (C.collar (r, w))) = K.trans (qmk (hC.foldPath r w)) →
      D.liftPotential Q (C.collar (r, w)) =
        (((D.twist (D.side (C.collar (r, w))) K).toPath.trans (K.map (D.copy false))).cast rfl
          (hC.copy_seamMap r false).symm).trans (C.out r w) := by
    intro r w K hK
    rw [liftPotential, hK, map_trans_quotient,
      trans_cast (D.copy_seam a₀.2 false _) (hC.copy_seamMap r _).symm (D.copy_side _).symm,
      hC.map_copy_foldPath (D.copy_side _), ← D.map_copy_eq_twist,
      Path.Homotopic.Quotient.cast_cast]
  set E := qmk (((Γ.map continuous_fst).map hC.seamMap.continuous).map continuous_subtype_val)
  have hE : (C.out s u).trans (qmk (Γ.map C.isOpenEmbedding.continuous)) =
      ((E.map (D.copy false)).cast (hC.copy_seamMap s false).symm
        (hC.copy_seamMap s' false).symm).trans (C.out s' u') := by
    rw [C.out_trans_collar Γ]
    congr 1
    simp only [E, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg qmk (Path.ext (funext fun t => (hC.copy_seamMap _ false).symm))
  rw [hC.conjValue_fold_collar Q L L' hL hL' Γ, conjValue, hW s u L hL, hW s' u' L' hL',
    cancel_out _ _ _ _ _ _ _ _ hE, map_inv]
  set ε := D.twist (D.side (C.collar (s, u))) L
  set ε' := D.twist (D.side (C.collar (s', u'))) L'
  rw [show FundamentalGroup.fromPath ((ε.toPath.trans (L.map (D.copy false))).trans
      ((E.map (D.copy false)).trans (ε'.toPath.trans (L'.map (D.copy false))).symm)) =
      ε'⁻¹ * FundamentalGroup.map (D.copy false) a₀
        (FundamentalGroup.fromPath (L.trans (E.trans L'.symm))) * ε by
    show _ = FundamentalGroup.fromPath (ε.toPath.trans
      (((L.trans (E.trans L'.symm)).map (D.copy false)).trans ε'.toPath.symm))
    simp only [map_trans_quotient, map_symm_quotient, Canon.quotient_trans_symm,
      Path.Homotopic.Quotient.trans_assoc]]
  group
  rfl

section

variable {ι : Type*} (a : ι → D.seam) (γ : ∀ j, Path (a j : X) (a₀ : X))

omit hC in
/-- The reflection of a class to the seam through a chosen point. -/
theorem inl_crossing_mul_flipElem (k : Quotient (a₀ : X) (a₀ : X)) (j : ι) {e : D.seam}
    (d : Path (a j) e) :
    SemidirectProduct.inl (D.crossing a₀ (a := e) ((k.trans ((qmk (γ j)).symm.trans
          (qmk (d.map continuous_subtype_val)))).map (D.copy false))) * D.flipElem a₀ =
      D.flipMap a γ (MirrorGroup.incl _ (FundamentalGroup.fromPath k)⁻¹ * MirrorGroup.mirror _ j *
        MirrorGroup.incl _ (FundamentalGroup.fromPath k)) := by
  rw [← Path.Homotopic.Quotient.trans_assoc, D.crossing_map_seam, map_trans_quotient,
    show k.map (D.copy false) =
      (FundamentalGroup.map (D.copy false) a₀ (FundamentalGroup.fromPath k)).toPath from rfl,
    D.crossing_trans_loop, map_mul (D.flipMap a γ), map_mul (D.flipMap a γ), flipMap_incl,
    flipMap_incl, flipMap_mirror, map_inv, map_inv, map_mul, map_mul, map_inv, reflectionElem]
  simp only [mul_assoc, D.flipElem_mul_inl]

end

end LowDimensionalTopology.Doubling

end
