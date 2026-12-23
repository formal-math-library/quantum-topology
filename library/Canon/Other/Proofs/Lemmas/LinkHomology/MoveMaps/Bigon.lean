import Canon.Other.Proofs.Lemmas.LinkHomology.MoveMaps.HeightSign
import Canon.Other.Proofs.Lemmas.LinkHomology.MoveMaps.Homotopy
import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Homology

/-!
# The chain maps of a second move

`ρ₂` and the retraction onto the surviving summand followed by its inverse extend the
correspondence of `ρ₂`.
-/

namespace Canon.LinkHomology.ReidemeisterTwoData

open LinearMap KhovanovGenerator

variable {R : Type*} [CommRing R] {D D' : LinkDiagram} (M : ReidemeisterTwoData D D')

variable (hD' : D'.IsPlanar)
include hD'

omit hD' in
theorem corresponds_iff (v : KhovanovGenerator D.toUnorientedDiagram → R)
    (w : KhovanovGenerator D'.toUnorientedDiagram → R) :
    M.Corresponds R v w ↔ w = M.survivorMap R (heightSign R D v) := by
  set t := M.transfer R (heightSign R D v)
  have hc : differentialComponent R D'.toUnorientedDiagram {M.crossingA, M.crossingB}
      {M.crossingB} {M.crossingA, M.crossingB} t =
        M.project R (true, true) (bracketDifferential R D'.toUnorientedDiagram 0 0
          (M.project R (false, true) t)) := by
    have h := M.differentialComponent_eq (R := R) (false, true) (true, true)
    rw [M.resolved_ft, M.resolved_tt] at h
    rw [h]
    rfl
  have hs : M.survivorMap R (heightSign R D v) =
      M.project R (false, true) t - M.onSmallCircle R .one (M.project R (true, true)
        (bracketDifferential R D'.toUnorientedDiagram 0 0 (M.project R (false, true) t))) := rfl
  have hd : t - M.onSmallCircle R .one (differentialComponent R D'.toUnorientedDiagram
      {M.crossingA, M.crossingB} {M.crossingB} {M.crossingA, M.crossingB} t) =
        M.survivorMap R (heightSign R D v) := by
    rw [hc, hs, M.project_transfer]
  rw [← hd]
  rfl

theorem exists_extensionPair :
    ∃ f g, IsExtensionPair (M.Corresponds R) f g := by
  classical
  set d := bracketDifferential R D'.toUnorientedDiagram 0 0
  set dD := bracketDifferential R D.toUnorientedDiagram 0 0
  have hsq := M.isCancellableSquare (R := R) (η := 0) (τ := 0) hD'
  set u := M.onSmallCircle R .one
  set π := IsCancellableSquare.survivor d u (M.project R) ∘ₗ
    IsCancellableSquare.retractSurvivor d (M.retraction R) (M.project R) with hπ
  set hs := heightSign R D
  let e := LinearEquiv.ofInjective (M.transfer R) M.transfer_injective
  have hret : ∀ y, IsCancellableSquare.retractSurvivor d (M.retraction R) (M.project R) y ∈
      LinearMap.range (M.transfer R) := fun y => by
    rw [M.range_transfer]
    exact supportProjection_mem _
  let inv := e.symm.toLinearMap ∘ₗ
    (IsCancellableSquare.retractSurvivor d (M.retraction R) (M.project R)).codRestrict _ hret
  have hinv : ∀ y, M.transfer R (inv y) =
      IsCancellableSquare.retractSurvivor d (M.retraction R) (M.project R) y := fun y =>
    congrArg Subtype.val (e.apply_symm_apply ⟨_, hret y⟩)
  let f := M.survivorMap R ∘ₗ hs
  let g := hs ∘ₗ inv
  have hfg : f ∘ₗ g = π := LinearMap.ext fun y => by
    show M.survivorMap R (hs (hs (inv y))) = _
    rw [show hs (hs (inv y)) = inv y from heightSign_heightSign _,
      survivorMap, LinearMap.comp_apply, hinv]
    rfl
  have hgf : g ∘ₗ f = LinearMap.id := LinearMap.ext fun v => by
    have h1 : inv (M.survivorMap R (hs v)) = hs v := M.transfer_injective <| by
      rw [hinv, survivorMap, LinearMap.comp_apply, hsq.retractSurvivor_survivor,
        M.project_transfer]
    show hs (inv (M.survivorMap R (hs v))) = v
    rw [h1]
    exact heightSign_heightSign v
  have hfd : ∀ v, d (f v) = f (dD v) := fun v => by
    show d (M.survivorMap R (hs v)) = M.survivorMap R (hs (dD v))
    rw [M.differential_survivorMap hD',
      show bracketDifferential R D.toUnorientedDiagram 0 0 (hs v) = -hs (dD v) from
        bracketDifferential_heightSign v, map_neg]
    simp
  have hf : RaisesBidegree R f (1, 1) := by
    have := (raisesBidegree_heightSign (R := R) (D := D)).comp
      (M.raisesBidegree_survivorMap (R := R) hD')
    rw [zero_add] at this
    exact this
  have hπdeg : RaisesBidegree R π 0 := by
    have hp : RaisesBidegree R (M.project R (false, true)) 0 := raisesBidegree_supportProjection _
    have hdr := (M.raisesBidegree_retraction (R := R) hD').comp
      (raisesBidegree_bracketDifferential (R := R) hD')
    have h0 : ((-1 : ℤ), (0 : ℤ)) + ((1 : ℤ), (0 : ℤ)) = 0 := rfl
    rw [h0] at hdr
    have h1 : RaisesBidegree R
        (IsCancellableSquare.retractSurvivor d (M.retraction R) (M.project R)) 0 := by
      have := (raisesBidegree_id.add hdr.neg).comp hp
      rw [add_zero] at this
      simpa [IsCancellableSquare.retractSurvivor, sub_eq_add_neg] using this
    have := h1.comp (M.raisesBidegree_survivor (R := R) hD')
    rwa [add_zero] at this
  have hfinj : Function.Injective f := fun v w hvw => by
    simpa using (LinearMap.congr_fun hgf v).symm.trans
      ((congrArg g hvw).trans (LinearMap.congr_fun hgf w))
  have hg : RaisesBidegree R g (-(1, 1)) := hf.of_comp_injective hfinj (hfg ▸ hπdeg)
  have hπd : ∀ y, π (d y) = d (π y) := fun y => by
    rw [hπ, LinearMap.comp_apply, LinearMap.comp_apply, hsq.d_survivor,
      show M.project R (false, true) (IsCancellableSquare.retractSurvivor d (M.retraction R)
        (M.project R) y) = IsCancellableSquare.retractSurvivor d (M.retraction R) (M.project R) y
        from hsq.pr_self _ _, hsq.retractSurvivor_d]
  have hgd : ∀ y, dD (g y) = g (d y) := fun y => hfinj <| by
    rw [← hfd]
    show d ((f ∘ₗ g) y) = (f ∘ₗ g) (d y)
    rw [hfg, hπd]
  obtain ⟨hpos, hneg⟩ := M.numCrossings_signs
  refine ⟨f, g,
    { isChainMap := isKhovanovChainMap_of_raisesBidegree hf (by simp [hneg])
        (by simp [hpos, hneg]) hfd
      isChainMap_inv := isKhovanovChainMap_of_raisesBidegree hg (by simp [hneg])
        (by simp [hpos, hneg]) hgd
      homotopic_left := by rw [hgf]; exact AreChainHomotopic.refl
      homotopic_right := ⟨IsCancellableSquare.contraction d u (M.retraction R) (M.project R), by
        rw [hfg]
        exact hsq.sub_survivor_retractSurvivor⟩
      map_eq := fun v w hvw => ((M.corresponds_iff v w).1 hvw).symm
      inv_eq := fun v w hvw => by
        rw [(M.corresponds_iff v w).1 hvw]
        exact LinearMap.congr_fun hgf v
      exists_left := fun y => ⟨_, (M.corresponds_iff _ _).2 rfl⟩
      exists_right := fun v => ⟨v, (M.corresponds_iff _ _).2 rfl⟩ }⟩

end Canon.LinkHomology.ReidemeisterTwoData
