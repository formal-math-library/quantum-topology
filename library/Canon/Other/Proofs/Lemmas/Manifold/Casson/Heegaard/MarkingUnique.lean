import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingUnique.ChangeWords
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingUnique.RelatorAutomorphism
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingUnique.CrossingSense
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingUnique.PuncturedMarking
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.PairBasic

/-!
# Two markings of one splitting have the same intersection number

A homeomorphism of the surface takes the generators of one marking to those of the other, and the
crossing fixes its sense. Once it fixes a puncture it gives an automorphism of the free group of
the punctured surface that fixes the relator, and such a change keeps the number.

## Main results

* `Canon.CassonHeegaard.intersectionNumber_eq_of_markings`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff unitInterval
open FundamentalGroup (fundamentalGroupMulEquivOfPath fromPath)

namespace Canon.CassonHeegaard

/-- In genus at most one an intersection number is zero. -/
theorem intersectionNumber_eq_zero_of_le_one {g : ℕ} (hg : g ≤ 1)
    (wU wV : Fin g × Fin 2 → FreeGroup (Fin g)) : intersectionNumber wU wV = 0 := by
  have key : ∀ n, (∃ Φ, HasIntersectionNumber wU wV Φ n) → n = 0 := by
    rintro n ⟨Φ, hΦ⟩
    unfold HasIntersectionNumber at hΦ
    obtain ⟨-, -, -, R, s, hR, -, hn⟩ := hΦ
    have h0 : R = ∅ := Finset.eq_empty_of_forall_notMem fun p hp =>
      not_isIrreducibleTuple_of_le_one hg p.1 (hR p hp).1
    rw [hn, h0]
    simp
  unfold intersectionNumber
  split_ifs with h
  · exact key _ h.choose_spec
  · rfl

/-- The end of an isotopy changes loops by the path of the base point. -/
theorem map_eq_equivOfPath_track {S : Type*} [TopologicalSpace S] (H : C(I × S, S)) (f : S ≃ₜ S)
    (h0 : ∀ z, H (0, z) = z) (h1 : ∀ z, H (1, z) = f z) (x : S) (z : FundamentalGroup S x) :
    FundamentalGroup.map (f : C(S, S)) x z = fundamentalGroupMulEquivOfPath
      ((⟨H, h0, h1⟩ : (ContinuousMap.id S).Homotopy (f : C(S, S))).evalAt x) z := by
  induction z using Path.Homotopic.Quotient.ind with | mk γ =>
  set F : (ContinuousMap.id S).Homotopy (f : C(S, S)) := ⟨H, h0, h1⟩
  have h := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt F γ)
  simp only [Path.Homotopic.Quotient.mk_trans] at h
  show Path.Homotopic.Quotient.mk (γ.map f.continuous) = (Path.Homotopic.Quotient.mk
    (F.evalAt x)).symm.trans ((Path.Homotopic.Quotient.mk γ).trans (.mk (F.evalAt x)))
  rw [show (Path.Homotopic.Quotient.mk γ).trans (.mk (F.evalAt x)) =
    (Path.Homotopic.Quotient.mk (F.evalAt x)).trans (.mk (γ.map f.continuous)) from h,
    ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {g : ℕ} {U V : Set M}

/-- Two markings of one splitting have the same intersection number. -/
theorem intersectionNumber_eq_of_markings (m m' : HeegaardMarking o g U V) :
    intersectionNumber m.leftWord m.rightWord = intersectionNumber m'.leftWord m'.rightWord := by
  have := m.splitting.t2Space
  have : ConnectedSpace ↥(U ∩ V) :=
    isConnected_iff_connectedSpace.1 m.splitting.isConnected_inter
  have := m.splitting.connectedSpace (ι := Subtype.val) continuous_subtype_val
    (Subtype.range_coe : range (Subtype.val : ↥(U ∩ V) → M) = U ∩ V)
  have hS := isClosedTopologicalManifold_inter o m.splitting
  have hSo := isOrientableManifold_inter o m.splitting
  rcases le_or_gt g 1 with hg | hg
  · rw [intersectionNumber_eq_zero_of_le_one hg, intersectionNumber_eq_zero_of_le_one hg]
  obtain ⟨y, e, x', x'', θ, c, w, ℓ, he, he0, hℓ, hR, hθ⟩ :=
    exists_puncturedMarking hS hSo hg m.generators
  obtain ⟨h, q, hh, hq⟩ := exists_homeomorph_of_markings m m' hg
  obtain ⟨H, f, hinj, h0, h1, hfy⟩ := exists_isotopy_apply_eq hS (h y) y
  have hf : PreservesSense o U V f := by
    rw [show (f : ↥(U ∩ V) → ↥(U ∩ V)) = fun z => H (1, z) from funext fun z => (h1 z).symm]
    exact PreservesSense.of_isotopy m.splitting H hinj h0
  have hor := (hh.comp m.splitting h.continuous h.injective f.continuous f.injective hf)
    |>.isOrientationPreservingAt_conj m.splitting (h.trans f).continuous (h.trans f).injective he
      (v := 0) (by simp [he0, hfy])
  obtain ⟨s, p, hsR, hs⟩ := exists_relatorAutomorphism he he0 θ w ℓ hℓ hR (h.trans f)
    (by simp [hfy]) hor
  set gen : Fin g × Fin 2 → FundamentalGroup ↥(U ∩ V) m.base :=
    fun j => ![m.a j.1, m.b j.1] j.2
  let val : C(↥({y}ᶜ : Set ↥(U ∩ V)), ↥(U ∩ V)) := ⟨Subtype.val, continuous_subtype_val⟩
  have hθ' : ∀ z, FundamentalGroup.map val x' (θ z) =
      fundamentalGroupMulEquivOfPath c (FreeGroup.lift gen z) :=
    DFunLike.congr_fun (FreeGroup.ext_hom ((FundamentalGroup.map val x').comp θ.toMonoidHom)
      ((fundamentalGroupMulEquivOfPath c).toMonoidHom.comp (FreeGroup.lift gen))
      fun j => by simp [gen, hθ, val])
  let τ := (⟨H, h0, h1⟩ : (ContinuousMap.id ↥(U ∩ V)).Homotopy
    (f : C(↥(U ∩ V), ↥(U ∩ V)))).evalAt (h m.base)
  let P : Path (h m.base) (x' : ↥(U ∩ V)) :=
    ((τ.cast rfl rfl).trans (c.map (h.trans f).continuous)).trans p
  have key : ∀ j, fundamentalGroupMulEquivOfPath c (FreeGroup.lift gen (s (FreeGroup.of j))) =
      fundamentalGroupMulEquivOfPath P
        (FundamentalGroup.map (h : C(↥(U ∩ V), ↥(U ∩ V))) m.base (gen j)) := by
    intro j
    rw [← hθ', hs, hθ', FreeGroup.lift_apply_of, map_equivOfPath]
    refine Eq.trans ?_ ((equivOfPath_trans _ p _).trans
      (congrArg (fundamentalGroupMulEquivOfPath p) (equivOfPath_trans _ _ _))).symm
    refine congrArg (fundamentalGroupMulEquivOfPath p)
      (congrArg (fundamentalGroupMulEquivOfPath (c.map (h.trans f).continuous)) ?_)
    refine Eq.trans ?_ (map_eq_equivOfPath_track H f h0 h1 _ _)
    generalize gen j = z
    induction z using Path.Homotopic.Quotient.ind with | mk γ => rfl
  refine (intersectionNumber_eq_of_generators m m' s hsR ((c.trans P.symm).trans q)
    fun j => ?_).symm
  rw [equivOfPath_trans, equivOfPath_trans, key, equivOfPath_symm, MulEquiv.symm_apply_apply]
  exact (hq j).symm

end Canon.CassonHeegaard

end
