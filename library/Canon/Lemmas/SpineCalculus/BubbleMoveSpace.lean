/-
The space after a bubble move.
-/
import Canon.Lemmas.SpineCalculus.Moves.Bubble.Triangulation
import Canon.SpineCalculus.BubbleMove

/-!
# The space after a bubble move

Two gluings that differ by a renaming of tetrahedra and of their vertices have homeomorphic glued
spaces. Two bubble moves at the same side of one triangulation differ by such a renaming, and in a
Hausdorff space one of them keeps the space, so each does up to homeomorphism.

## Main results

* `SpineCalculus.nonempty_homeomorph_of_renaming`: renamed gluings give homeomorphic spaces.
* `SpineCalculus.BubbleMove.nonempty_homeomorph`: a bubble move keeps the space of a quasi-regular
  triangulation up to homeomorphism.
-/

noncomputable section

open Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'}

/-- A point of a side is identified with the point of the neighbouring side that has the same
coordinates at glued vertices. -/
theorem quotMk_eq_of_neighbourSide (T : GluedTetrahedra M)
    (p q : Σ t, TuraevViro.truncatedTetrahedron (T.ideal t)) (a : Fin 4)
    (hp : (p.2 : Fin 4 → ℝ) a = 0)
    (h1 : q.1 = (T.neighbourSide p.1 a).1)
    (h2 : (q.2 : Fin 4 → ℝ) = (p.2 : Fin 4 → ℝ) ∘ (T.gluingPerm p.1 a).symm) :
    (Quot.mk _ p : GluedSpace T.side T.perm T.ideal) = Quot.mk _ q := by
  obtain ⟨f, b, h⟩ := T.exists_side_eq (p.1, a)
  obtain ⟨t, x⟩ := p
  obtain ⟨rfl, rfl⟩ : (T.side (f, b)).1 = t ∧ (T.side (f, b)).2 = a := by simp [h]
  cases b
  · rw [neighbourSide_side_false] at h1
    rw [gluingPerm_side_false] at h2
    exact Quot.sound ⟨f, rfl, hp, h1, h2⟩
  · rw [neighbourSide_side_true] at h1
    rw [gluingPerm_side_true, Equiv.symm_symm] at h2
    refine (Quot.sound ⟨f, h1, ?_, rfl, ?_⟩).symm
    · rw [h2, Function.comp_apply, T.perm_apex]
      exact hp
    · funext c
      simp [h2]

/-- A renaming of tetrahedra and vertices under which the gluings agree gives a continuous map of
the glued spaces. -/
theorem exists_continuous_of_renaming (e : T.Tet → T'.Tet) (σ : T.Tet → Perm (Fin 4))
    (hi : ∀ t a, T'.ideal (e t) (σ t a) ↔ T.ideal t a)
    (hn : ∀ t a, T'.neighbourSide (e t) (σ t a) =
      (e (T.neighbourSide t a).1, σ (T.neighbourSide t a).1 (T.neighbourSide t a).2))
    (hg : ∀ t a, T'.gluingPerm (e t) (σ t a) =
      σ (T.neighbourSide t a).1 * T.gluingPerm t a * (σ t)⁻¹) :
    ∃ F : GluedSpace T.side T.perm T.ideal → GluedSpace T'.side T'.perm T'.ideal,
      Continuous F ∧ ∀ (p : Σ t, TuraevViro.truncatedTetrahedron (T.ideal t))
        (q : Σ t, TuraevViro.truncatedTetrahedron (T'.ideal t)), q.1 = e p.1 →
          (q.2 : Fin 4 → ℝ) = (p.2 : Fin 4 → ℝ) ∘ (σ p.1).symm →
            F (Quot.mk _ p) = Quot.mk _ q := by
  let φ : (Σ t, TuraevViro.truncatedTetrahedron (T.ideal t)) →
      Σ t, TuraevViro.truncatedTetrahedron (T'.ideal t) :=
    fun p => ⟨e p.1, fun a => p.2.1 ((σ p.1).symm a),
      ⟨fun a => p.2.2.1.1 _, (Equiv.sum_comp (σ p.1).symm p.2.1).trans p.2.2.1.2⟩,
      fun a ha => p.2.2.2 _ ((hi p.1 _).1 (by rwa [Equiv.apply_symm_apply]))⟩
  have hφ : Continuous φ := continuous_sigma fun t => by
    dsimp only [φ]
    refine continuous_sigmaMk.comp (Continuous.subtype_mk ?_ _)
    exact continuous_pi fun a => (continuous_apply _).comp continuous_subtype_val
  have hglue : ∀ p q, GlueStep T.side T.perm T.ideal p q →
      (Quot.mk _ (φ p) : GluedSpace T'.side T'.perm T'.ideal) = Quot.mk _ (φ q) := by
    rintro ⟨t, x⟩ ⟨u, y⟩ ⟨f, ht, hx, hu, hy⟩
    obtain rfl : t = _ := ht
    obtain rfl : u = _ := hu
    refine quotMk_eq_of_neighbourSide T' _ _ (σ (T.side (f, false)).1 (T.side (f, false)).2)
      ?_ ?_ ?_
    · simpa [φ] using hx
    · simp [φ, hn, T.neighbourSide_side_false]
    · show (fun a => y.1 ((σ (T.side (f, true)).1).symm a)) = _
      rw [hg, T.neighbourSide_side_false, T.gluingPerm_side_false]
      funext c
      simp [φ, Perm.mul_def, Perm.inv_def]
      exact congrFun hy _
  refine ⟨Quot.lift (fun p => Quot.mk _ (φ p)) hglue,
    continuous_quot_lift _ (continuous_quot_mk.comp hφ), ?_⟩
  rintro p ⟨u, y⟩ h1 h2
  obtain rfl : u = e p.1 := h1
  exact congrArg (Quot.mk _) (Sigma.subtype_ext rfl h2.symm)

/-- Gluings that differ by a renaming of tetrahedra and vertices give homeomorphic spaces. -/
theorem nonempty_homeomorph_of_renaming (e : T.Tet ≃ T'.Tet) (σ : T.Tet → Perm (Fin 4))
    (hi : ∀ t a, T'.ideal (e t) (σ t a) ↔ T.ideal t a)
    (hn : ∀ t a, T'.neighbourSide (e t) (σ t a) =
      (e (T.neighbourSide t a).1, σ (T.neighbourSide t a).1 (T.neighbourSide t a).2))
    (hg : ∀ t a, T'.gluingPerm (e t) (σ t a) =
      σ (T.neighbourSide t a).1 * T.gluingPerm t a * (σ t)⁻¹) :
    Nonempty (M ≃ₜ M') := by
  obtain ⟨F, hF, hFv⟩ := exists_continuous_of_renaming e σ hi hn hg
  have key : ∀ (u : T'.Tet) (b : Fin 4), ∃ t a, e t = u ∧ σ t a = b := fun u b =>
    ⟨e.symm u, (σ _).symm b, e.apply_symm_apply u, Equiv.apply_symm_apply _ b⟩
  obtain ⟨G, hG, hGv⟩ := exists_continuous_of_renaming (T := T') (T' := T) e.symm
    (fun u => (σ (e.symm u)).symm)
    (fun u b => by obtain ⟨t, a, rfl, rfl⟩ := key u b; simp [hi])
    (fun u b => by obtain ⟨t, a, rfl, rfl⟩ := key u b; simp [hn])
    (fun u b => by
      obtain ⟨t, a, rfl, rfl⟩ := key u b
      ext c
      simp [hn, hg, Perm.mul_def, Perm.inv_def])
  have hGF : ∀ x, G (F x) = x := Quot.ind fun p => by
    rw [hFv p ⟨e p.1, fun a => p.2.1 ((σ p.1).symm a),
      ⟨fun a => p.2.2.1.1 _, (Equiv.sum_comp (σ p.1).symm p.2.1).trans p.2.2.1.2⟩,
      fun a ha => p.2.2.2 _ ((hi p.1 _).1 (by rwa [Equiv.apply_symm_apply]))⟩ rfl rfl]
    exact hGv _ p (by simp) (by funext a; simp)
  have hFG : ∀ y, F (G y) = y := Quot.ind fun q => by
    rw [hGv q ⟨e.symm q.1, fun a => q.2.1 (σ (e.symm q.1) a),
      ⟨fun a => q.2.2.1.1 _, (Equiv.sum_comp (σ (e.symm q.1)) q.2.1).trans q.2.2.1.2⟩,
      fun a ha => q.2.2.2 _ (by simpa using (hi _ _).2 ha)⟩ rfl (by funext a; simp)]
    exact hFv _ q (by simp) (by funext a; simp)
  exact ⟨(T.homeo.symm.trans
    { toFun := F, invFun := G, left_inv := hGF, right_inv := hFG,
      continuous_toFun := hF, continuous_invFun := hG }).trans T'.homeo⟩

namespace BubbleMove

/-- Glued vertices are ideal together, seen from any side. -/
theorem ideal_gluingPerm_iff (T : GluedTetrahedra M) {t : T.Tet} {a c : Fin 4} (hc : c ≠ a) :
    T.ideal (T.neighbourSide t a).1 (T.gluingPerm t a c) ↔ T.ideal t c := by
  obtain ⟨f, b, h⟩ := T.exists_side_eq (t, a)
  obtain ⟨rfl, rfl⟩ : (T.side (f, b)).1 = t ∧ (T.side (f, b)).2 = a := by simp [h]
  cases b
  · rw [neighbourSide_side_false, gluingPerm_side_false]
    exact T.ideal_perm f c hc
  · rw [neighbourSide_side_true, gluingPerm_side_true]
    have hne : (T.perm f).symm c ≠ (T.side (f, false)).2 := fun e => hc <| by
      rw [← T.perm_apex f, ← e, Equiv.apply_symm_apply]
    simpa using (T.ideal_perm f _ hne).symm

/-- A vertex of a new tetrahedron is ideal if it is an ideal vertex of the face. -/
theorem ideal_pillow_iff (m : BubbleMove T T') (i : Fin 2) (v : Fin 4) :
    T'.ideal (m.pillow i) (m.label i v) ↔ v ≠ 3 ∧ T.ideal m.outerSide.1 (m.outerMap v) := by
  have h0 : ∀ v, T'.ideal (m.pillow 0) (m.label 0 v) ↔
      v ≠ 3 ∧ T.ideal m.outerSide.1 (m.outerMap v) := fun v => by
    rcases eq_or_ne v 3 with rfl | hv
    · simpa using m.ideal_centre
    · have h := ideal_gluingPerm_iff T' (t := (m.keep m.outerSide.1).1) (a := m.outerSide.2)
        (c := m.outerMap v) fun e => hv (m.outerMap.injective (e.trans m.outerMap_apex.symm))
      rw [m.glue_first.1, m.glue_first.2, m.ideal_keep] at h
      simpa [hv, Perm.mul_apply, Perm.inv_def] using h
  fin_cases i
  · exact h0 v
  · obtain ⟨o, ho, hov⟩ := (by decide : ∀ v : Fin 4, ∃ o, o ≠ 3 ∧ o ≠ v) v
    have h := ideal_gluingPerm_iff T' (t := m.pillow 0) (a := m.label 0 o) (c := m.label 0 v)
      ((m.label 0).injective.ne hov.symm)
    rw [(m.glue_inner o ho).1, (m.glue_inner o ho).2, h0] at h
    simpa [Perm.mul_apply, Perm.inv_def] using h

open Classical in
/-- The tetrahedra after a bubble move are the two new ones and the old ones. -/
def tetEquiv (m : BubbleMove T T') : Fin 2 ⊕ T.Tet ≃ T'.Tet :=
  ((Equiv.ofInjective _ m.pillow_injective).sumCongr m.keep).trans
    (Equiv.sumCompl fun t => t ∈ Set.range m.pillow)

/-- The first two are the new tetrahedra. -/
@[simp]
theorem tetEquiv_inl (m : BubbleMove T T') (i : Fin 2) : m.tetEquiv (.inl i) = m.pillow i := rfl

/-- The others are the old tetrahedra. -/
@[simp]
theorem tetEquiv_inr (m : BubbleMove T T') (t : T.Tet) : m.tetEquiv (.inr t) = (m.keep t).1 := rfl

/-- Bubble moves at one side with the same names of its vertices lead to homeomorphic spaces. -/
theorem nonempty_homeomorph_of_eq {N : Type*} [TopologicalSpace N] {S : GluedTetrahedra N}
    (m : BubbleMove T T') (n : BubbleMove T S) (hs : n.outerSide = m.outerSide)
    (hm : n.outerMap = m.outerMap) : Nonempty (M' ≃ₜ N) := by
  let σ : Fin 2 ⊕ T.Tet → Perm (Fin 4) :=
    Sum.elim (fun i => n.label i * (m.label i)⁻¹) fun _ => 1
  let e : T'.Tet ≃ S.Tet := m.tetEquiv.symm.trans n.tetEquiv
  let τ : T'.Tet → Perm (Fin 4) := fun u => σ (m.tetEquiv.symm u)
  have ep : ∀ i, e (m.pillow i) = n.pillow i := fun i => by simp [e, ← tetEquiv_inl]
  have ek : ∀ t, e (m.keep t).1 = (n.keep t).1 := fun t => by simp [e, ← tetEquiv_inr]
  have τp : ∀ i, τ (m.pillow i) = n.label i * (m.label i)⁻¹ := fun i => by
    simp [τ, σ, ← tetEquiv_inl]
  have τk : ∀ t, τ (m.keep t).1 = 1 := fun t => by simp [τ, σ, ← tetEquiv_inr]
  let good : T'.Tet × Fin 4 → Prop := fun s =>
    S.neighbourSide (e s.1) (τ s.1 s.2) = (e (T'.neighbourSide s.1 s.2).1,
        τ (T'.neighbourSide s.1 s.2).1 (T'.neighbourSide s.1 s.2).2) ∧
      S.gluingPerm (e s.1) (τ s.1 s.2) =
        τ (T'.neighbourSide s.1 s.2).1 * T'.gluingPerm s.1 s.2 * (τ s.1)⁻¹
  have back : ∀ s, good s → good (T'.neighbourSide s.1 s.2) := by
    rintro ⟨u, b⟩ ⟨h1, h2⟩
    have h3 := S.neighbourSide_neighbourSide (e u) (τ u b)
    have h4 := S.gluingPerm_neighbourSide (e u) (τ u b)
    rw [h1] at h3 h4
    refine ⟨?_, ?_⟩
    · rw [T'.neighbourSide_neighbourSide]
      exact h3
    · rw [T'.neighbourSide_neighbourSide, T'.gluingPerm_neighbourSide]
      refine h4.trans ?_
      rw [h2]
      simp [← Perm.inv_def, mul_assoc]
  have first : good ((m.keep m.outerSide.1).1, m.outerSide.2) := by
    obtain ⟨a, b⟩ := n.glue_first
    rw [hs] at a b
    simp only [good, ek, τk, Perm.one_apply, m.glue_first.1, m.glue_first.2, ep, τp, a, b, hm]
    simp [Perm.mul_apply, mul_assoc]
  have second : good ((m.keep (T.neighbourSide m.outerSide.1 m.outerSide.2).1).1,
      (T.neighbourSide m.outerSide.1 m.outerSide.2).2) := by
    obtain ⟨a, b⟩ := n.glue_second
    rw [hs] at a b
    simp only [good, ek, τk, Perm.one_apply, m.glue_second.1, m.glue_second.2, ep, τp, a, b, hm]
    simp [Perm.mul_apply, mul_assoc]
  have inner : ∀ o : Fin 4, o ≠ 3 → good (m.pillow 0, m.label 0 o) := fun o ho => by
    obtain ⟨a, b⟩ := n.glue_inner o ho
    simp only [good, ep, τp, (m.glue_inner o ho).1, (m.glue_inner o ho).2, Perm.mul_apply,
      Perm.inv_def, Equiv.symm_apply_apply, a, b]
    simp [Perm.mul_def, Equiv.ext_iff]
  have all : ∀ s, good s := by
    rintro ⟨u, b⟩
    obtain ⟨i | t, rfl⟩ := m.tetEquiv.surjective u
    · obtain ⟨o, rfl⟩ := (m.label i).surjective b
      simp only [tetEquiv_inl]
      rcases eq_or_ne o 3 with rfl | ho
      · fin_cases i
        · simpa [m.glue_first.1] using back _ first
        · simpa [m.glue_second.1] using back _ second
      · fin_cases i
        · exact inner o ho
        · simpa [(m.glue_inner o ho).1] using back _ (inner o ho)
    · simp only [tetEquiv_inr]
      by_cases h1 : (t, b) = m.outerSide
      · simpa [← h1] using first
      by_cases h2 : (t, b) = T.neighbourSide m.outerSide.1 m.outerSide.2
      · simpa [← h2] using second
      obtain ⟨a, a'⟩ := n.glue_keep t b (hs ▸ h1) (hs ▸ h2)
      simp [good, ek, τk, (m.glue_keep t b h1 h2).1, (m.glue_keep t b h1 h2).2, a, a']
  refine nonempty_homeomorph_of_renaming e τ (fun u a => ?_) (fun u a => (all (u, a)).1)
    fun u a => (all (u, a)).2
  obtain ⟨i | t, rfl⟩ := m.tetEquiv.surjective u
  · obtain ⟨v, rfl⟩ := (m.label i).surjective a
    simp [ep, τp, Perm.inv_def, ideal_pillow_iff, hs, hm]
  · simp only [tetEquiv_inr, ek, τk, Perm.one_apply, n.ideal_keep, m.ideal_keep]

/-- A bubble move of a quasi-regular triangulation of a Hausdorff space keeps the space up to
homeomorphism. -/
theorem nonempty_homeomorph [T2Space M] (m : BubbleMove T T') (hT : T.IsQuasiRegular) :
    Nonempty (M ≃ₜ M') := by
  obtain ⟨⟨f, b⟩, hfb⟩ := T.side.surjective m.outerSide
  exact (nonempty_homeomorph_of_eq m
    (bubbleMove hT f b m.outerMap (by rw [m.outerMap_apex, ← hfb])) hfb rfl).map Homeomorph.symm

end BubbleMove

end SpineCalculus

end
