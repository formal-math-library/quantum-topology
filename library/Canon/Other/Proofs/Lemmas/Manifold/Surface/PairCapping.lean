import Canon.Other.Proofs.Lemmas.Manifold.ComponentInduction
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.CappedEuler
import Canon.Other.Proofs.Lemmas.Manifold.PuncturedSurface.Rank
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PairSides
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# The two capped sides of a bounding pair

Cut along the cores of a bounding pair and capped, a connected closed surface becomes two
connected closed surfaces: the capped subsurface, with the discs on its sides of the bands, and
the capped outside, with the other two discs. Their Euler characteristics are determined by those
of the surface and of the subsurface.

## Main results

* `Canon.IsPairSide.exists_parts`: the two parts;
* `Canon.BandCapping.preservesOrientationAt_disc_congr`: whether a disc is positive depends only
  on the side of the band.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon

/-- Two points removed lower the Euler characteristic of a surface by two. -/
theorem HasEulerChar.compl_pair {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [T1Space X] {p q : X} (hpq : p ≠ q) {χ : ℤ}
    (h : HasEulerChar X χ) : HasEulerChar ↥({p, q}ᶜ : Set X) (χ - 2) := by
  let O : TopologicalSpace.Opens X := ⟨{p}ᶜ, isOpen_compl_singleton⟩
  have hO : HasEulerChar O (χ - 1) :=
    h.compl_point (by rw [manifoldInterior_eq_univ_of_chartedSpace]; exact mem_univ _)
  let q' : O := ⟨q, hpq.symm⟩
  have h2 := hO.compl_point (a := q')
    (by rw [manifoldInterior_eq_univ_of_chartedSpace]; exact mem_univ _)
  let e : ↥({q'}ᶜ : Set O) ≃ₜ ↥({p, q}ᶜ : Set X) :=
    { toFun := fun x => ⟨x.1.1, fun hx => hx.elim x.1.2 fun hx => x.2 (Subtype.ext hx)⟩
      invFun := fun x => ⟨⟨x.1, fun hx => x.2 (Or.inl hx)⟩,
        fun hx => x.2 (Or.inr (congrArg Subtype.val hx))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [show χ - 2 = χ - 1 - 1 by ring]
  exact h2.of_homeomorph e

namespace BandCapping

/-- Whether a disc of a capped surface is positive does not depend on the surface, if the bands
are positive. -/
theorem preservesOrientationAt_disc_congr {S S' : ClosedOrientedManifold 2} {n : ℕ}
    {e : Fin n → ℝ × ℝ → S.carrier} {e' : Fin n → ℝ × ℝ → S'.carrier}
    (C : BandCapping S e) (C' : BandCapping S' e') (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hd : Pairwise (Disjoint on fun i => range (e i))) (he' : ∀ i, IsAnnularBand (𝓡 2) (e' i))
    (hd' : Pairwise (Disjoint on fun i => range (e' i)))
    (hp : ∀ i, IsOrientationPreserving Skein.Torus.planeManifoldOrientation S.orientation (e i))
    (hp' : ∀ i, IsOrientationPreserving Skein.Torus.planeManifoldOrientation S'.orientation (e' i))
    {k : Fin n × Bool}
    (h : PreservesOrientationAt (standardOrientation 2) C.surface.orientation (C.disc k) 0) :
    PreservesOrientationAt (standardOrientation 2) C'.surface.orientation (C'.disc k) 0 := by
  obtain ⟨i, b⟩ := k
  let G : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q => turnPolar (q.1, coreSide b * q.2)
  have hG : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) G (0, coreSide b) :=
    ((contDiff_turnPolar.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))).contMDiff
      _).mdifferentiableAt (n := ∞) (by simp)
  -- on the side of the band the disc after polar coordinates is positive
  have side : ∀ {X : ClosedOrientedManifold 2} {f : Fin n → ℝ × ℝ → X.carrier}
      (D : BandCapping X f), (∀ i, IsAnnularBand (𝓡 2) (f i)) →
      Pairwise (Disjoint on fun i => range (f i)) →
      (∀ i, IsOrientationPreserving Skein.Torus.planeManifoldOrientation X.orientation (f i)) →
      PreservesOrientationAt Skein.Torus.planeManifoldOrientation D.surface.orientation
        (D.disc (i, b) ∘ G) (0, coreSide b) := fun {X f} D hf hfd hfp => by
    have hmem : f i (0, coreSide b) ∈ coreCompl f :=
      apply_mem_coreCompl hf hfd i (coreSide_ne_zero b)
    have hcomp : PreservesOrientationAt Skein.Torus.planeManifoldOrientation D.surface.orientation
        (D.toFun ∘ f i) (0, coreSide b) :=
      (D.preservesOrientationAt _ hmem).comp (hfp i (0, coreSide b))
        ((D.contMDiffOn_toFun.contMDiffAt
          ((isOpen_coreCompl hf).mem_nhds hmem)).mdifferentiableAt (by simp))
        ((hf i).contMDiff.mdifferentiableAt (by simp))
    refine hcomp.congr ?_
    have hpos : ∀ᶠ q in 𝓝 ((0 : ℝ), coreSide b), 0 < coreSide b * q.2 :=
      (continuous_const.mul continuous_snd).continuousAt.eventually
        (lt_mem_nhds (show 0 < coreSide b * coreSide b by rw [coreSide_mul_self]; exact one_pos))
    filter_upwards [hpos] with q hq
    exact (D.toFun_band i b q hq).symm
  have every : ∀ {X : ClosedOrientedManifold 2} {f : Fin n → ℝ × ℝ → X.carrier}
      (D : BandCapping X f) {v w : EuclideanSpace ℝ (Fin 2)},
      PreservesOrientationAt (standardOrientation 2) D.surface.orientation (D.disc (i, b)) v →
      PreservesOrientationAt (standardOrientation 2) D.surface.orientation (D.disc (i, b)) w :=
    fun {X f} D v w hv => hv.of_isPreconnected isPreconnected_univ
      (fun y _ => (D.isLocalDiffeomorph_disc _).contMDiff.contMDiffAt.of_le (by simp))
      (fun y _ => bijective_differential (D.isLocalDiffeomorph_disc _ y) (by simp))
      (mem_univ v) (mem_univ w)
  have hGp : PreservesOrientationAt Skein.Torus.planeManifoldOrientation (standardOrientation 2)
      G (0, coreSide b) :=
    PreservesOrientationAt.of_comp_left (every C h) (side C he hd hp)
      ((C.isLocalDiffeomorph_disc _ _).mdifferentiableAt (by simp)) hG
  exact every C' (hGp.of_comp_right (side C' he' hd' hp')
    ((C'.isLocalDiffeomorph_disc _ _).mdifferentiableAt (by simp)) hG)

end BandCapping

variable {S : ClosedOrientedManifold 2} {P : Set S.carrier} {h : ℕ}
  {a b : ℝ × ℝ → S.carrier} {W : Set S.carrier}

/-- A point of a punctured disc of the capped surface comes from a point of its band, which is in
the subsurface exactly for the first band's left side and the second band's right side. -/
theorem IsPairSide.exists_band_point (hab : IsBoundingPair S.orientation P h a b)
    (hW : IsPairSide h a b W) (C : BandCapping S ![a, b]) (i : Fin 2) (s : Bool)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    ∃ x ∈ coreCompl ![a, b], C.toFun x = C.disc (i, s) v ∧ x ∈ range (![a, b] i) ∧
      (x ∈ W ↔ s = ![true, false] i) := by
  have hn := norm_pos_iff.2 hv
  set q : ℝ × ℝ := ((Complex.orthonormalBasisOneI.repr.symm v).arg / (2 * π), coreSide s * ‖v‖)
  have hq : q.2 ≠ 0 := mul_ne_zero (coreSide_ne_zero s) hn.ne'
  refine ⟨![a, b] i q, apply_mem_coreCompl hab.isAnnularBand_pair hab.pairwise_disjoint_pair i hq,
    ?_, mem_range_self q, ?_⟩
  · rw [C.toFun_band i s q (by rw [← mul_assoc, coreSide_mul_self, one_mul]; exact hn),
      ← mul_assoc, coreSide_mul_self, one_mul, turnPolar_arg]
  · fin_cases i <;> cases s <;>
      simp [hW.mem_left, hW.mem_right, q, coreSide, hv]

/-- The capped surface of a bounding pair is made of two connected parts: the capped subsurface
and the capped outside. -/
theorem IsPairSide.exists_parts [ConnectedSpace S.carrier]
    (hab : IsBoundingPair S.orientation P h a b) (hW : IsPairSide h a b W)
    (C : BandCapping S ![a, b]) {χ : ℤ} (hχ : HasEulerChar S.carrier χ) :
    ∃ U V : TopologicalSpace.Opens C.surface.carrier,
      IsCompl (U : Set C.surface.carrier) V ∧ IsConnected (U : Set C.surface.carrier) ∧
      IsConnected (V : Set C.surface.carrier) ∧ HasEulerChar U (surfaceEulerChar h 2 + 2) ∧
      HasEulerChar V (χ + 2 - surfaceEulerChar h 2) ∧
      (∀ x ∈ coreCompl ![a, b], C.toFun x ∈ U ↔ x ∈ W) ∧
      ∀ i s, C.disc (i, s) 0 ∈ U ↔ s = ![true, false] i := by
  set cc := coreCompl ![a, b]
  have hcc : IsOpen cc := isOpen_coreCompl hab.isAnnularBand_pair
  have hinj : InjOn C.toFun cc := C.leftInvOn.injOn
  have hcentre : ∀ k x, x ∈ cc → C.toFun x ≠ C.disc k 0 := fun k x hx e =>
    C.mapsTo_toFun hx ⟨k, e.symm⟩
  have hdinj : ∀ k k', C.disc k 0 = C.disc k' 0 → k = k' := fun k k' e => by_contra fun hne =>
    disjoint_left.1 (C.disjoint_disc hne) (mem_range_self 0) ⟨0, e.symm⟩
  have himg : ∀ A ⊆ cc, C.toFun '' A =
      (range fun k => C.disc k 0)ᶜ ∩ C.invFun ⁻¹' A := fun A hA => by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨C.mapsTo_toFun (hA hx), by rwa [mem_preimage, C.leftInvOn (hA hx)]⟩
    · rintro ⟨hy, hyA⟩
      exact ⟨C.invFun y, hyA, C.rightInvOn hy⟩
  have hopen : ∀ A ⊆ cc, IsOpen A → IsOpen (C.toFun '' A) := fun A hA hAo => by
    rw [himg A hA]
    exact C.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage
      (finite_range _).isClosed.isOpen_compl hAo
  -- a part: an open piece of the surface with the centres on its sides
  let piece : Set S.carrier → (Fin 2 → Bool) → Set C.surface.carrier := fun A σ =>
    C.toFun '' A ∪ range fun i => C.disc (i, σ i) 0
  have hpiece : ∀ A ⊆ cc, IsOpen A → IsConnected A → ∀ σ : Fin 2 → Bool,
      (∀ i, ∀ x ∈ cc, (∃ v, v ≠ 0 ∧ C.toFun x = C.disc (i, σ i) v) → x ∈ A) →
      IsOpen (piece A σ) ∧ IsConnected (piece A σ) := fun A hA hAo hAc σ hσ => by
    have hpd : ∀ i v, v ≠ 0 → C.disc (i, σ i) v ∈ C.toFun '' A := fun i v hv => by
      obtain ⟨x, hx, hxe, -, -⟩ := hW.exists_band_point hab C i (σ i) hv
      exact ⟨x, hσ i x hx ⟨v, hv, hxe⟩, hxe⟩
    constructor
    · have : piece A σ = C.toFun '' A ∪ ⋃ i, range (C.disc (i, σ i)) := by
        refine Subset.antisymm (union_subset_union_right _ ?_) (union_subset subset_union_left ?_)
        · rintro _ ⟨i, rfl⟩
          exact mem_iUnion.2 ⟨i, mem_range_self 0⟩
        · refine iUnion_subset fun i => ?_
          rintro _ ⟨v, rfl⟩
          rcases eq_or_ne v 0 with rfl | hv
          exacts [Or.inr ⟨i, rfl⟩, Or.inl (hpd i v hv)]
      rw [this]
      exact (hopen A hA hAo).union (isOpen_iUnion fun i =>
        (C.isLocalDiffeomorph_disc _).isOpenMap.isOpen_range)
    · have him : IsConnected (C.toFun '' A) :=
        hAc.image _ (C.contMDiffOn_toFun.continuousOn.mono hA)
      refine him.subset_closure subset_union_left (union_subset subset_closure ?_)
      rintro _ ⟨i, rfl⟩
      have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure {0}ᶜ :=
        dense_compl_singleton 0 0
      have hmem := mem_closure_image (f := C.disc (i, σ i))
        (C.isLocalDiffeomorph_disc _).contMDiff.continuous.continuousAt h0
      have hsub : C.disc (i, σ i) '' {0}ᶜ ⊆ C.toFun '' A :=
        image_subset_iff.2 fun v hv => hpd i v hv
      exact closure_mono hsub hmem
  have hin : W ∩ cc ⊆ cc := inter_subset_right
  have hout : Wᶜ ⊆ cc := hW.compl_subset_coreCompl
  let σ : Fin 2 → Bool := ![true, false]
  obtain ⟨hUo, hUc⟩ := hpiece (W ∩ cc) hin hW.isOpen_inter
    (hW.isConnected_inter hab.disjoint hab.isBand_left) σ fun i x hx ⟨v, hv, hxe⟩ => by
      obtain ⟨x', hx', hxe', -, hiff⟩ := hW.exists_band_point hab C i (σ i) hv
      exact ⟨hinj hx' hx (hxe'.trans hxe.symm) ▸ hiff.2 rfl, hx⟩
  obtain ⟨hVo, hVc⟩ := hpiece Wᶜ hout hW.isClosed.isOpen_compl (hab.isConnected_compl_side hW)
    (fun i => !σ i) fun i x hx ⟨v, hv, hxe⟩ => by
      obtain ⟨x', hx', hxe', -, hiff⟩ := hW.exists_band_point hab C i (!σ i) hv
      exact hinj hx' hx (hxe'.trans hxe.symm) ▸ fun hx'' =>
        Bool.not_ne_self _ (hiff.1 hx'')
  let U : TopologicalSpace.Opens C.surface.carrier := ⟨_, hUo⟩
  let V : TopologicalSpace.Opens C.surface.carrier := ⟨_, hVo⟩
  have hside : ∀ x ∈ cc, C.toFun x ∈ U ↔ x ∈ W := fun x hx => by
    refine ⟨fun h' => ?_, fun h' => Or.inl ⟨x, ⟨h', hx⟩, rfl⟩⟩
    rcases h' with ⟨y, hy, hye⟩ | ⟨i, hi⟩
    · exact hinj hy.2 hx hye ▸ hy.1
    · exact absurd hi.symm (hcentre _ x hx)
  have hdisc : ∀ i s, C.disc (i, s) 0 ∈ U ↔ s = σ i := fun i s => by
    refine ⟨fun h' => ?_, fun h' => Or.inr ⟨i, by rw [h']⟩⟩
    rcases h' with ⟨y, hy, hye⟩ | ⟨j, hj⟩
    · exact absurd hye (hcentre _ y hy.2)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hdinj _ _ hj)
      rfl
  have hUV : IsCompl (U : Set C.surface.carrier) V := by
    refine ⟨disjoint_left.2 fun y hyU hyV => ?_, codisjoint_iff.2 (eq_univ_of_forall fun y => ?_)⟩
    · rcases hyV with ⟨x, hx, rfl⟩ | ⟨i, rfl⟩
      · exact hx ((hside x (hout hx)).1 hyU)
      · exact Bool.not_ne_self _ ((hdisc i _).1 hyU)
    · by_cases hy : y ∈ range fun k => C.disc k 0
      · obtain ⟨⟨i, s⟩, rfl⟩ := hy
        rcases Bool.eq_or_eq_not s (σ i) with rfl | rfl
        exacts [Or.inl (Or.inr ⟨i, rfl⟩), Or.inr (Or.inr ⟨i, rfl⟩)]
      · by_cases hx : C.invFun y ∈ W
        exacts [Or.inl (Or.inl ⟨_, ⟨hx, C.mapsTo_invFun hy⟩, C.rightInvOn hy⟩),
          Or.inr (Or.inl ⟨_, hx, C.rightInvOn hy⟩)]
  -- the Euler characteristic of the first part
  have hUcl : IsClosed (U : Set C.surface.carrier) := hUV.symm.compl_eq ▸ V.isOpen.isClosed_compl
  have hVcl : IsClosed (V : Set C.surface.carrier) := hUV.compl_eq ▸ U.isOpen.isClosed_compl
  obtain ⟨χU, hχU, -⟩ := (C.surface.part U hUcl).exists_hasEulerChar
  obtain ⟨χV, hχV, -⟩ := (C.surface.part V hVcl).exists_hasEulerChar
  let c : Fin 2 → U := fun i => ⟨C.disc (i, σ i) 0, (hdisc i _).2 rfl⟩
  have hc : c 0 ≠ c 1 := fun e => by
    simpa using congrArg Prod.fst (hdinj _ _ (congrArg Subtype.val e))
  have hto : ∀ x : ↥(W ∩ cc),
      (⟨C.toFun x, Or.inl ⟨x, x.2, rfl⟩⟩ : U) ∈ ({c 0, c 1}ᶜ : Set U) := fun x => by
    rintro (h' | h') <;> exact hcentre _ _ x.2.2 (congrArg Subtype.val h')
  have hfrom : ∀ y : ↥({c 0, c 1}ᶜ : Set U), y.1.1 ∈ (range fun k => C.disc k 0)ᶜ ∧
      C.invFun y.1.1 ∈ W ∩ cc := fun y => by
    rcases y.1.2 with ⟨x, hx, hxe⟩ | ⟨i, hi⟩
    · refine ⟨fun ⟨k, hk⟩ => hcentre k x hx.2 (hxe.trans hk.symm), ?_⟩
      rw [← hxe, C.leftInvOn hx.2]
      exact hx
    · exact absurd (show y.1 ∈ ({c 0, c 1} : Set U) by
        rw [show y.1 = c i from Subtype.ext hi.symm]; fin_cases i <;> simp) y.2
  let e : ↥(W ∩ cc) ≃ₜ ↥({c 0, c 1}ᶜ : Set U) :=
    { toFun := fun x => ⟨⟨C.toFun x, Or.inl ⟨x, x.2, rfl⟩⟩, hto x⟩
      invFun := fun y => ⟨C.invFun y.1.1, (hfrom y).2⟩
      left_inv := fun x => Subtype.ext (C.leftInvOn x.2.2)
      right_inv := fun y => Subtype.ext (Subtype.ext (C.rightInvOn (hfrom y).1))
      continuous_toFun := ((C.contMDiffOn_toFun.continuousOn.comp_continuous
        continuous_subtype_val fun x => x.2.2).subtype_mk _).subtype_mk hto
      continuous_invFun := (C.contMDiffOn_invFun.continuousOn.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) fun y => (hfrom y).1).subtype_mk
          fun y => (hfrom y).2 }
  have h2 := (hW.hasEulerChar_inter.of_homeomorph e).unique
    (HasEulerChar.compl_pair hc (hχU : HasEulerChar U χU))
  have hsum := (((show HasEulerChar U χU from hχU).union_of_disjoint U.isOpen V.isOpen
    hUV.disjoint (show HasEulerChar V χV from hχV)).of_homeomorph
      ((Homeomorph.setCongr hUV.sup_eq_top).trans (Homeomorph.Set.univ _))).unique
        (C.hasEulerChar χ hχ)
  refine ⟨U, V, hUV, hUc, hVc, ?_, ?_, hside, hdisc⟩
  · rwa [show surfaceEulerChar h 2 + 2 = χU by omega]
  · rwa [show χ + 2 - surfaceEulerChar h 2 = χV by push_cast at hsum; omega]

end Canon

end
