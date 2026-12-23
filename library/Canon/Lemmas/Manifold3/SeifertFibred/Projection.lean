/-
Seifert fibrations given by a projection with tubes over its values.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.TubeOfFibred

/-!
# Seifert fibrations from projections

A map `Ψ` of a compact orientable 3-manifold onto a Hausdorff space `B` defines a Seifert
fibration with base `B` as soon as every point is over the centre of an open tube on which `Ψ` is
the projection of a fibred solid torus onto its space of fibres, followed by an injection.

## Main definitions and results

* `Manifold3.IsTubeOver`: such a tube.
* `Manifold3.exists_seifertFibration_of_isTubeOver`: the fibration.
-/

open Set Topology Metric

noncomputable section

namespace Manifold3

variable {M B : Type*} [TopologicalSpace M]

/-- The tube `φ` of type `(k, n)` lies over the part `range j` of `B`: it is all of its preimage
and there `Ψ` is the projection onto the space of fibres followed by `j`. -/
structure IsTubeOver (Ψ : M → B) (k : ℤ) (n : ℕ) (φ : ℂ × Circle → M) (j : ℂ → B) : Prop where
  /-- The tube is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding φ
  /-- The two invariants are coprime. -/
  isCoprime : IsCoprime k n
  /-- The multiplicity is not zero. -/
  ne_zero : n ≠ 0
  /-- The space of fibres of the tube is embedded in `B`. -/
  injective : Function.Injective j
  /-- The projection on the tube. -/
  apply_eq : ∀ a, Ψ (φ a) = j (tubeProj k n a)
  /-- The tube is the whole preimage. -/
  mem_range : ∀ x ζ, Ψ x = j ζ → x ∈ range φ

namespace IsTubeOver

variable {Ψ : M → B} {k : ℤ} {n : ℕ} {φ : ℂ × Circle → M} {j : ℂ → B} (h : IsTubeOver Ψ k n φ j)
include h

/-- The points with the value of a point of the tube form its orbit. -/
theorem eq_iff (a : ℂ × Circle) (x : M) :
    Ψ (φ a) = Ψ x ↔ ∃ θ, x = φ (tubeAct k n θ a) := by
  constructor
  · intro hx
    obtain ⟨b, rfl⟩ := h.mem_range x _ (hx.symm.trans (h.apply_eq a))
    rw [h.apply_eq, h.apply_eq] at hx
    obtain ⟨θ, hθ⟩ := (tubeProj_eq_iff h.isCoprime h.ne_zero).1 (h.injective hx)
    exact ⟨θ, congrArg φ hθ⟩
  · rintro ⟨θ, rfl⟩
    rw [h.apply_eq, h.apply_eq, tubeProj_tubeAct]

/-- The tube is a tube of a fibration by the point inverses of `Ψ`. -/
theorem isTube {S : SeifertFibration M} (hS : S.fibres = Setoid.ker Ψ) : S.IsTube k n φ :=
  ⟨h.isOpenEmbedding, h.isCoprime, h.ne_zero, fun a x => by rw [hS]; exact h.eq_iff a x⟩

/-- The points over the centre are those of the core. -/
theorem exists_of_apply_eq_zero {x : M} (hx : Ψ x = j 0) : ∃ w, x = φ (0, w) := by
  obtain ⟨⟨z, w⟩, rfl⟩ := h.mem_range x 0 hx
  rw [h.apply_eq] at hx
  exact ⟨w, by rw [show z = 0 from (tubeProj_eq_zero_iff h.ne_zero).1 (h.injective hx)]⟩

/-- The local model of the partition by point inverses around a point over the centre. -/
theorem exists_nhds {x : M} (hx : Ψ x = j 0) :
    ∃ (N : Set M) (p q : ℤ) (e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {y | (Setoid.ker Ψ).r y x} ∧ (∀ a ∈ N, ∀ b, (Setoid.ker Ψ).r a b → b ∈ N) ∧
        IsCoprime p q ∧ q ≠ 0 ∧
        ∀ a b : N, (Setoid.ker Ψ).r a b ↔ (fibredSolidTorus p q).r (e a) (e b) := by
  let f : closedBall (0 : ℂ) 1 × Circle → M := φ ∘ Prod.map Subtype.val id
  have hf : IsEmbedding f :=
    h.isOpenEmbedding.isEmbedding.comp (IsEmbedding.subtypeVal.prodMap .id)
  refine ⟨range f, k, n, hf.toHomeomorph.symm, ?_, ?_, h.isCoprime,
    Int.natCast_ne_zero.2 h.ne_zero, ?_⟩
  · refine mem_nhdsSet_iff_exists.2 ⟨φ '' {a | ‖a.1‖ < 1},
      h.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_fst.norm continuous_const), ?_, ?_⟩
    · intro y hy
      obtain ⟨w, rfl⟩ := h.exists_of_apply_eq_zero ((show Ψ y = Ψ x from hy).trans hx)
      exact mem_image_of_mem φ (by simp)
    · rintro _ ⟨⟨w, a⟩, hw, rfl⟩
      exact ⟨(⟨w, mem_closedBall_zero_iff.2 (le_of_lt (show ‖w‖ < 1 from hw))⟩, a), rfl⟩
  · rintro _ ⟨u, rfl⟩ b hb
    obtain ⟨θ, rfl⟩ := (h.eq_iff _ _).1 hb
    exact ⟨solidTorusAct k n θ u, congrArg φ (Prod.ext (by simp [tubeAct, solidTorusAct_fst])
      (by simp [tubeAct, solidTorusAct_snd]))⟩
  · rintro ⟨_, ⟨u, rfl⟩⟩ ⟨_, ⟨v, rfl⟩⟩
    have hs' : ∀ u, hf.toHomeomorph.symm ⟨f u, mem_range_self u⟩ = u := fun u =>
      hf.toHomeomorph.symm_apply_apply u
    rw [hs', hs', fibredSolidTorus_rel_iff]
    refine (h.eq_iff _ _).trans (exists_congr fun θ => ?_)
    change φ ((v.1 : ℂ), v.2) = φ (tubeAct k n θ ((u.1 : ℂ), u.2)) ↔ _
    rw [h.isOpenEmbedding.injective.eq_iff, Prod.ext_iff, Prod.ext_iff]
    simp [tubeAct, solidTorusAct_fst, solidTorusAct_snd, Subtype.ext_iff]

/-- The core of a fibred solid torus of the tube is the preimage of the centre. -/
theorem mem_core_iff [T2Space M] {S : SeifertFibration M} (hS : S.fibres = Setoid.ker Ψ) {r : ℝ}
    (hr : 0 < r) (x : M) : x ∈ ((h.isTube hS).toFibredTube hr).core ↔ Ψ x = j 0 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    change Ψ (φ ((r : ℂ) * y.1, y.2)) = j 0
    rw [h.apply_eq, show (y.1 : ℂ) = 0 from hy, mul_zero,
      (tubeProj_eq_zero_iff h.ne_zero).2 rfl]
  · intro hx
    obtain ⟨w, rfl⟩ := h.exists_of_apply_eq_zero hx
    exact ⟨(⟨0, mem_closedBall_self zero_le_one⟩, w), rfl, congrArg φ (by simp)⟩

/-- Fibred solid tori of tubes over disjoint parts of `B` are disjoint. -/
theorem disjoint_range [T2Space M] {S : SeifertFibration M} (hS : S.fibres = Setoid.ker Ψ) {r : ℝ}
    (hr : 0 < r) {k' : ℤ} {n' : ℕ} {φ' : ℂ × Circle → M} {j' : ℂ → B}
    (h' : IsTubeOver Ψ k' n' φ' j') (hjj : ∀ ζ ζ', j ζ ≠ j' ζ') :
    Disjoint (range ((h.isTube hS).toFibredTube hr).toFun)
      (range ((h'.isTube hS).toFibredTube hr).toFun) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
  have := congrArg Ψ hz
  change Ψ (φ' ((r : ℂ) * z.1, z.2)) = Ψ (φ ((r : ℂ) * y.1, y.2)) at this
  rw [h.apply_eq, h'.apply_eq] at this
  exact hjj _ _ this.symm

end IsTubeOver

/-- **The Seifert fibration of a projection.** -/
theorem exists_seifertFibration_of_isTubeOver [TopologicalSpace B] [CompactSpace M] [T2Space B]
    (hM : IsOrientableManifold M) {Ψ : M → B} (hc : Continuous Ψ) (hs : Function.Surjective Ψ)
    (hloc : ∀ x, ∃ (k : ℤ) (n : ℕ) (φ : ℂ × Circle → M) (j : ℂ → B),
      IsTubeOver Ψ k n φ j ∧ Ψ x = j 0) :
    ∃ S : SeifertFibration M, S.fibres = Setoid.ker Ψ ∧ Nonempty (Quotient S.fibres ≃ₜ B) := by
  refine ⟨SeifertFibration.ofLocalModels hM (Setoid.ker Ψ) fun x => ?_, rfl, ?_⟩
  · obtain ⟨k, n, φ, j, hφ, hx⟩ := hloc x
    exact hφ.exists_nhds hx
  · let φ : Quotient (Setoid.ker Ψ) → B := Quotient.lift Ψ fun _ _ hab => hab
    have hφ : Function.Bijective φ :=
      ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ hab => Quotient.sound hab,
        fun P => let ⟨x, hx⟩ := hs P; ⟨Quotient.mk _ x, hx⟩⟩
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφ) (hc.quotient_lift _)⟩

end Manifold3

end
