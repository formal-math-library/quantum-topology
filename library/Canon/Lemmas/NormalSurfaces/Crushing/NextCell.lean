/-
A cell and the next one along a chain have one image at their common hexagon.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.CoreCells

/-!
# The next cell along a chain

A point of a cell with a vanishing coordinate lies in an entry or an exit face of a chain.  From a
point in an exit face the cell on the other side has a point glued to it, and the two have the
same image after crushing, or images glued by the crushed gluing at the end of the chain.

## Main results

* `NormalSurfaces.IsCentralData.eq_of_cellRep`, `NormalSurfaces.IsCentralData.exists_face`.
* `NormalSurfaces.IsCentralData.exists_next`.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv Set NormalSurface TetrahedralGluing

namespace NormalSurfaces.IsCentralData

variable {τ : Type} [Finite τ] {g : TetrahedralGluing τ} {q : τ → Option (Fin 3)}
  {x : τ × Fin 10 → ℕ} {η ε : ℝ} (H : IsCentralData g q x η ε)
include H

/-- A point of a tetrahedron lies in one cell at most. -/
theorem eq_of_cellRep {a a' : CellPoint g q x η ε} (h : H.cellRep a = H.cellRep a') : a = a' := by
  obtain ⟨i, y⟩ := a
  obtain ⟨i', y'⟩ := a'
  obtain ⟨ht, hy⟩ := Sigma.mk.inj_iff.1 h
  have hval : (y : Fin 4 → ℝ) = y' := congrArg Subtype.val (eq_of_heq hy)
  suffices hi : i = i' by
    subst hi
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hval))
  rcases i with t | s <;> rcases i' with t' | s'
  · exact congrArg _ (Subtype.ext ht)
  · exfalso
    have h1 := placeKind_spec s'
    rw [show (placeFace s').1 = t.1 from ht.symm, t.2] at h1
    cases h1
  · exfalso
    have h1 := placeKind_spec s
    rw [show (placeFace s).1 = t'.1 from ht, t'.2] at h1
    cases h1
  · replace ht : (placeFace s).1 = (placeFace s').1 := ht
    have hk : placeKind s' = placeKind s := by
      have h1 := placeKind_spec s'
      rw [← ht, placeKind_spec s] at h1
      exact (Option.some.inj h1).symm
    have hy' := y'.2.2
    rw [← hval, ← ht, hk] at hy'
    have hQ := H.squares_ne_zero (placeKind_spec s)
    rcases eq_or_ne (placeFace s').2 (placeFace s).2 with e | e
    · obtain ⟨h1, h2⟩ := chainFace_injective (g := g) s.2.2.le s'.2.2.le (Prod.ext ht e.symm)
      obtain ⟨⟨f, hf⟩, j⟩ := s
      obtain ⟨⟨f', hf'⟩, j'⟩ := s'
      obtain rfl : f = f' := h1
      rw [show j = j' from Fin.ext h2]
    rcases eq_or_ne (placeFace s').2 (squareMate (placeKind s) (placeFace s).2) with e' | e'
    · exfalso
      refine partner_chainFace_ne (g := g) s.1.2 s'.1.2 (j := s.2 + 1) s.2.2 s'.2.2.le ?_
      rw [← chainTurn_placeFace_eq, chainTurn_placeFace]
      exact Prod.ext ht e'.symm
    · exact (prism_pair_disjoint H.margin hQ e e' y.2.1 y.2.2 hy').elim

/-- A point of a cell in a face is in the entry or in the exit face of a chain from an owner. -/
theorem exists_face (a : CellPoint g q x η ε) {b : Fin 4} (hb : (a.2 : Fin 4 → ℝ) b = 0) :
    ∃ f : Survivor q × Fin 4, IsOwner g f ∧ ∃ j ≤ chainLength g f, (cellTet a.1, b)
        = chainFace g f j ∨
      (cellTet a.1, b) = g.partner (chainFace g f j) := by
  obtain ⟨t | s, y⟩ := a
  · rcases isOwner_or (g := g) (f := (t, b)) with h | h
    · refine ⟨_, h, 0, Nat.zero_le _, .inr ?_⟩
      rw [chainFace_zero, g.partner_partner]
      rfl
    · refine ⟨_, h, chainLength g (crushPartner g (t, b)), le_rfl, .inl ?_⟩
      rw [chainFace_length, crushPartner_crushPartner]
      rfl
  · refine ⟨s.1.1, s.1.2, ?_⟩
    rcases prism_zero_coord H.margin y.2.2 hb with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨s.2, s.2.2.le, .inl rfl⟩
    · refine ⟨s.2 + 1, s.2.2, .inr ?_⟩
      rw [← chainTurn_placeFace_eq, chainTurn_placeFace]
      rfl

/-- The next cell, seen from a hexagon with the corners of the exit face. -/
theorem exists_next_of_frame {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {T : J → Finset I} {Hf Hf' : I → (Fin 4 → ℝ) → ℝ} {v v' : J → Fin 4 → ℝ}
    (h : IsCornerModel T Hf sumOne v) (h' : IsCornerModel T Hf' sumOne v') {i₀ : I} {t : τ}
    {b : Fin 4} (F : HexFrame T i₀ b) {f : Survivor q × Fin 4} (hf : IsOwner g f) {j : ℕ}
    (hexit : g.partner (t, b) = chainFace g f j) (ρ : Perm (Fin 4))
    (hv : ∀ e, v (F.corner e) = rimVertex x η ε t e.1)
    (hv' : ∀ e a, v' (F.corner e) (ρ a) =
      crushedPoint (chainDepth g f j) (g.vertexMap (t, b) * e.1) (chainPerm g f j a))
    (y : {y | y ∈ sumOne ∧ ∀ i, 0 ≤ Hf i y}) (hy : Hf i₀ y = 0)
    (hyb : (y : Fin 4 → ℝ) b = 0) :
    (∀ hj : j < chainLength g f, ∃ z : cellSet x η ε (.inr ⟨⟨f, hf⟩, ⟨j, hj⟩⟩ : CoreCell g q),
      (∀ a, (z : Fin 4 → ℝ) (g.vertexMap (t, b) a) = (y : Fin 4 → ℝ) a) ∧
      ∀ a, H.imageCoord (.inr ⟨⟨f, hf⟩, ⟨j, hj⟩⟩) z a =
        (cellMap h h' y : Fin 4 → ℝ) (ρ a)) ∧
    (j = chainLength g f → ∃ z : cellSet x η ε (.inl (crushPartner g f).1 : CoreCell g q),
      (∀ a, (z : Fin 4 → ℝ) (g.vertexMap (t, b) a) = (y : Fin 4 → ℝ) a) ∧
      (cellMap h h' y : Fin 4 → ℝ) (ρ f.2) = 0 ∧
      ∀ a, H.imageCoord (.inl (crushPartner g f).1) z (crushMap g f a) =
        (cellMap h h' y : Fin 4 → ℝ) (ρ a)) := by
  set vm := g.vertexMap (t, b)
  have hface : vm b = (chainFace g f j).2 := by
    show g.vertexMap (t, b) b = _
    rw [show b = ((t, b) : τ × Fin 4).2 from rfl, g.vertexMap_self, hexit]
  have hrim : ∀ (e : {e : Perm (Fin 4) // e 0 = b}) i,
      rimVertex x η ε t e.1 (vm⁻¹ i) = rimVertex x η ε (chainFace g f j).1 (vm * e.1) i := by
    rintro ⟨e, rfl⟩ i
    rw [← hexit]
    have h := rimVertex_glued (η := η) (ε := ε) (t := t) (e := e) H.flat (vm⁻¹ i)
    simp only [vm, Perm.inv_def, Equiv.apply_symm_apply] at h ⊢
    exact h.symm
  have hout : ∀ (e : {e : Perm (Fin 4) // e 0 = b}) i,
      v' (F.corner e) (ρ ((chainPerm g f j)⁻¹ i)) =
        crushedPoint (chainDepth g f j) (vm * e.1) i := fun e i => by
    rw [hv', Perm.inv_def, Equiv.apply_symm_apply]
  set φ : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ := LinearMap.funLeft ℝ ℝ ⇑vm⁻¹
  set φ' : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ :=
    LinearMap.funLeft ℝ ℝ ⇑(ρ * (chainPerm g f j)⁻¹)
  refine ⟨fun hj => ?_, fun hj => ?_⟩
  · let s : ChainPlace g q := ⟨⟨f, hf⟩, ⟨j, hj⟩⟩
    obtain ⟨z, hz, hz'⟩ := cellMap_agree (h := h) (h' := h') (h₂ := H.prismModel s)
      (h₂' := layerModel s) F (entryFrame (placeFace s).2) vm hface φ φ'
      (fun e => funext fun i => by
        simp only [φ, LinearMap.funLeft_apply, hv]
        exact hrim e i)
      (fun e => funext fun i => by
        simp only [φ', LinearMap.funLeft_apply, Perm.coe_mul, Function.comp_apply]
        exact hout e i) y hy
    refine ⟨z, fun a => ?_, fun a => ?_⟩
    · rw [hz]
      simp [φ, LinearMap.funLeft_apply]
    · show (cellMap (H.prismModel s) (layerModel s) z : Fin 4 → ℝ) (chainPerm g f j a) = _
      rw [hz']
      simp [φ', LinearMap.funLeft_apply]
  · subst hj
    have hface' : vm b = (crushPartner g f).2 := hface
    obtain ⟨z, hz, hz'⟩ := cellMap_agree (h := h) (h' := h')
      (h₂ := H.coreModel (crushPartner g f).1) (h₂' := shrunkModel g (crushPartner g f).1) F
      (coreFrame (crushPartner g f).2) vm hface' φ φ'
      (fun e => funext fun i => by
        simp only [φ, LinearMap.funLeft_apply, hv]
        exact hrim e i)
      (fun e => funext fun i => by
        simp only [φ', LinearMap.funLeft_apply, Perm.coe_mul, Function.comp_apply, hout]
        have hd : shrinking g (crushPartner g f).1 ((vm * e.1) 0) =
            chainDepth g f (chainLength g f) := by
          rw [Perm.mul_apply, e.2, hface', shrinking, chainDepth_length, faceDepth,
            if_neg (not_isOwner_crushPartner hf)]
        rw [← hd]
        rfl) y hy
    refine ⟨z, fun a => ?_, ?_, fun a => ?_⟩
    · rw [hz]
      simp [φ, LinearMap.funLeft_apply]
    · have hzb : coreForm x η ε (crushPartner g f).1.1 (.inl (crushPartner g f).2) z = 0 := by
        show (z : Fin 4 → ℝ) _ = 0
        rw [hz, ← hface']
        simp only [φ, LinearMap.funLeft_apply, Perm.inv_def, Equiv.symm_apply_apply]
        exact hyb
      have h1 := (cellMap_form_eq_zero_iff (H.coreModel (crushPartner g f).1)
        (shrunkModel g (crushPartner g f).1) z _).2 hzb
      simp only [shrunkForm, shrinking, faceDepth, if_neg (not_isOwner_crushPartner hf),
        sub_zero] at h1
      have h2 := congrFun hz' (crushPartner g f).2
      rw [← crushMap_self, ← chainPerm_length] at h1 h2
      exact (by simpa [φ', LinearMap.funLeft_apply] using h2.symm.trans h1)
    · show (cellMap (H.coreModel (crushPartner g f).1) (shrunkModel g (crushPartner g f).1) z :
          Fin 4 → ℝ) (crushMap g f a) = _
      rw [hz', ← chainPerm_length]
      simp [φ', LinearMap.funLeft_apply]

/-- **The next cell along a chain.**  A point in an exit face has a point glued to it in the cell
beyond, with the same image, or an image glued to its own at the end of the chain. -/
theorem exists_next (a : CellPoint g q x η ε) {b : Fin 4} (hb : (a.2 : Fin 4 → ℝ) b = 0)
    {f : Survivor q × Fin 4} (hf : IsOwner g f) {j : ℕ} (hj : j ≤ chainLength g f)
    (hexit : g.partner (cellTet a.1, b) = chainFace g f j) :
    (∀ hlt : j < chainLength g f,
      ∃ z : cellSet x η ε (.inr ⟨⟨f, hf⟩, ⟨j, hlt⟩⟩ : CoreCell g q),
        H.cellRep ⟨_, z⟩ = ⟨(chainFace g f j).1,
          relabelPoint (g.vertexMap (cellTet a.1, b))⁻¹ (H.cellRep a).2⟩ ∧
        H.imageRep ⟨_, z⟩ = H.imageRep a) ∧
    (j = chainLength g f → ∃ z : cellSet x η ε (.inl (crushPartner g f).1 : CoreCell g q),
        H.cellRep ⟨_, z⟩ = ⟨(chainFace g f j).1,
          relabelPoint (g.vertexMap (cellTet a.1, b))⁻¹ (H.cellRep a).2⟩ ∧
        imageTet a.1 = f.1 ∧ H.imageCoord a.1 a.2 f.2 = 0 ∧
        H.imageRep ⟨_, z⟩ = ⟨(crushPartner g f).1,
          relabelPoint (crushMap g f)⁻¹ (H.imageRep a).2⟩) := by
  -- the cell of the point is the one before the face
  obtain ⟨i, y⟩ := a
  suffices main : ∃ w : Fin 4 → ℝ, H.imageCoord i y = w ∧ imageTet i = f.1 ∧
      ((∀ hlt : j < chainLength g f,
          ∃ z : cellSet x η ε (.inr ⟨⟨f, hf⟩, ⟨j, hlt⟩⟩ : CoreCell g q),
          (∀ a, (z : Fin 4 → ℝ) (g.vertexMap (cellTet i, b) a) = (y : Fin 4 → ℝ) a) ∧
            ∀ a, H.imageCoord (.inr ⟨⟨f, hf⟩, ⟨j, hlt⟩⟩) z a = w a) ∧
        (j = chainLength g f → ∃ z : cellSet x η ε (.inl (crushPartner g f).1 : CoreCell g q),
          (∀ a, (z : Fin 4 → ℝ) (g.vertexMap (cellTet i, b) a) = (y : Fin 4 → ℝ) a) ∧
            w f.2 = 0 ∧
            ∀ a, H.imageCoord (.inl (crushPartner g f).1) z (crushMap g f a) = w a)) by
    obtain ⟨w, rfl, htet, h1, h2⟩ := main
    refine ⟨fun hlt => ?_, fun hlen => ?_⟩
    · obtain ⟨z, hz, hz'⟩ := h1 hlt
      refine ⟨z, Sigma.ext rfl (heq_of_eq (stdSimplex.ext (funext fun a => ?_))),
        Sigma.ext htet.symm (heq_of_eq (stdSimplex.ext (funext hz')))⟩
      show (z : Fin 4 → ℝ) a = (y : Fin 4 → ℝ) ((g.vertexMap (cellTet i, b))⁻¹ a)
      simpa [Perm.inv_def] using hz ((g.vertexMap (cellTet i, b))⁻¹ a)
    · obtain ⟨z, hz, h0, hz'⟩ := h2 hlen
      refine ⟨z, Sigma.ext (by rw [hlen, chainFace_length]; rfl)
        (heq_of_eq (stdSimplex.ext (funext fun a => ?_))), htet, h0,
        Sigma.ext rfl (heq_of_eq (stdSimplex.ext (funext fun a => ?_)))⟩
      · show (z : Fin 4 → ℝ) a = (y : Fin 4 → ℝ) ((g.vertexMap (cellTet i, b))⁻¹ a)
        simpa [Perm.inv_def] using hz ((g.vertexMap (cellTet i, b))⁻¹ a)
      · show H.imageCoord _ z a = H.imageCoord i y ((crushMap g f)⁻¹ a)
        simpa [Perm.inv_def] using hz' ((crushMap g f)⁻¹ a)
  have pinj : Function.Injective g.partner := Function.LeftInverse.injective g.partner_partner
  rcases i with t | s
  · obtain rfl : j = 0 := by
      by_contra hne
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
      obtain ⟨k, hk⟩ := exists_kind_chainFace (g := g) (show i < chainLength g f by omega)
      rw [chainFace_succ, chainStep] at hexit
      have h := congrArg Prod.fst (pinj hexit)
      change t.1 = (chainFace g f i).1 at h
      rw [← h, t.2] at hk
      cases hk
    have hft : f = (t, b) := by
      rw [chainFace_zero] at hexit
      have h := pinj hexit
      have h1 : t.1 = f.1.1 := (congrArg Prod.fst h :)
      have h2 : b = f.2 := (congrArg Prod.snd h :)
      exact Prod.ext (Subtype.ext h1.symm) h2.symm
    subst hft
    refine ⟨fun a =>
      (cellMap (H.coreModel t) (shrunkModel g t) y : Fin 4 → ℝ) ((1 : Perm (Fin 4)) a),
          funext fun a => congrFun (H.imageCoord_inl t y) a, rfl,
      H.exists_next_of_frame (H.coreModel t) (shrunkModel g t) (coreFrame b) hf hexit 1
        (fun e => rfl) (fun e a => ?_) y hb hb⟩
    show crushedPoint (shrinking g t (e.1 0)) e.1 a =
      crushedPoint _ (g.vertexMap (t.1, b) * e.1) (chainPerm g (t, b) 0 a)
    rw [chainPerm_zero, crushedPoint_mul, e.2, shrinking, faceDepth, if_pos hf]
  · set c := (placeFace s).2 with hc
    set m := squareMate (placeKind s) c with hm
    have hbm : b = m := by
      rcases prism_zero_coord H.margin y.2.2 hb with ⟨rfl, -⟩ | ⟨h, -⟩
      · exact absurd hexit (partner_chainFace_ne s.1.2 hf s.2.2.le hj)
      · exact h
    subst hbm
    have hnext : g.partner (chainTurn q (placeFace s)) = chainFace g f j := by
      rw [chainTurn_placeFace]; exact hexit
    rw [chainTurn_placeFace_eq, g.partner_partner] at hnext
    obtain ⟨hfs, hjs⟩ := chainFace_injective s.2.2 hj hnext
    subst hfs
    subst hjs
    have hy : prismForm x η ε (placeFace s).1 (placeKind s) c (.inl true) y = 0 := hb
    refine ⟨fun a => (cellMap (H.prismModel s) (layerModel s) y : Fin 4 → ℝ)
      (chainPerm g s.1.1 s.2 a), funext (H.imageCoord_inr s y), rfl,
      H.exists_next_of_frame (H.prismModel s) (layerModel s) (exitFrame c m) hf hexit _
        (fun e => ?_) (fun e a => ?_) y hy hb⟩
    · show rimVertex x η ε (placeFace s).1 (swap c m * (swap c m * e.1)) = _
      rw [← mul_assoc, swap_mul_self, one_mul]
      rfl
    · show crushedPoint (chainDepth g s.1.1 (s.2 + 1)) (swap c m * e.1)
          (chainPerm g s.1.1 s.2 a) = crushedPoint _ _ _
      rw [chainPerm_succ, Perm.mul_apply, stepMap, Perm.mul_apply,
        show g.vertexMap (chainTurn q (chainFace g s.1.1 s.2)) =
          g.vertexMap ((placeFace s).1, m) from congrArg _ (chainTurn_placeFace s),
        show cellTet (Sum.inr s : CoreCell g q) = (placeFace s).1 from rfl, crushedPoint_mul,
        show turnMap q (chainFace g s.1.1 s.2) = swap c m by
          rw [turnMap]; exact congrArg _ (congrArg Prod.snd (chainTurn_placeFace s))]
      rw [← crushedPoint_mul _ (swap c m) (swap c m * e.1) (chainPerm g s.1.1 s.2 a), ← mul_assoc,
        swap_mul_self, one_mul]

end NormalSurfaces.IsCentralData
