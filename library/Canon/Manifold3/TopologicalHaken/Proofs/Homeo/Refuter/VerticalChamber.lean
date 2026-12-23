/-
Models of the vertices of vertical chambers.
-/
import Canon.Lemmas.LowDimensionalTopology.Homeo.Chambers.Vertical
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.KindsModelled
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.VerticalVertexModel

/-!
# Vertical chambers

Let the stabiliser of a vertex be a mirror group over a bordered Seifert group whose regions lie
in periodic chains along the circles, with a neighbour for each circle without regions and for
each place along a chain, stabilised by the boundary subgroup or by the fibre and the two
neighbouring reflections.  The mirror group is a vertical group, so the vertex has a vertical
model whose fibre is that of the base.

## Main results

* `LowDimensionalTopology.Refuter.exists_vertexModel_vertical_chamber`.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Fibred LowDimensionalTopology.SeifertBordered
open LowDimensionalTopology.Chambers MulAction

noncomputable section

namespace LowDimensionalTopology.Refuter

/-- The change of direction of a chain is its own inverse. -/
theorem endShift_zero_endShift_zero (a : ℤˣ) (i : ℤ) : endShift a 0 (endShift a 0 i) = i := by
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    simp [endShift, show ((-1 : ℤˣ) = 1) = False by decide]

/-- The change of direction of a chain keeps congruences. -/
theorem dvd_endShift_zero_sub (a : ℤˣ) {d i i' : ℤ} (h : d ∣ i - i') :
    d ∣ endShift a 0 i - endShift a 0 i' := by
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    simp only [endShift, if_true, show ((-1 : ℤˣ) = 1) = False by decide, if_false, add_zero,
      zero_sub]
  · exact h
  · rw [show -i - 1 - (-i' - 1) = -(i - i') by ring]
    exact h.neg_right

variable {O X : Type} [Group O] [MulAction O X] {T : SimpleGraph X}
  {χ : O →* Multiplicative (ZMod 2)} {x : X}
  {G R : Type*} [Group G] {H : R → Subgroup G}
  {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}

/-- **A vertical chamber has a vertical model.** -/
theorem exists_vertexModel_vertical_chamber
    (e : MirrorGroup H ≃* stabilizer O x) (he : ∀ z, χ (e z : O) = MirrorGroup.parity H z)
    (φ : G ≃* BorderedGroup ε g n α β) (full : Fin n → Bool) (len : Fin n → ℕ)
    (hs : IsVerticalShape ε g α β full len)
    (y : Fin n → BorderedGroup ε g n α β) (a : Fin n → ℤˣ) (τ : Fin n → G) (h : Fin n → ℤ → G)
    (hτ : ∀ j, 0 < len j → ∃ b : ℤ,
      φ (τ j) = y j * (periph j ^ (a j : ℤ) * fibre ^ b) * (y j)⁻¹)
    (hh : ∀ j i, 0 < len j → h j (i + len j) = τ j * h j i)
    (ρ : ∀ j, 0 < len j → ℤ → R)
    (hρ : ∀ j hj j' hj' i i', ρ j hj i = ρ j' hj' i' ↔ j = j' ∧ (len j : ℤ) ∣ i - i')
    (hρs : ∀ z, ∃ j hj i, ρ j hj i = z)
    (hH : ∀ j hj i z, z ∈ H (ρ j hj i) ↔ (y j)⁻¹ * φ (h j i * z * (h j i)⁻¹) * y j ∈
      reflectionSubgroup ε g α β full len ⟨j, chainIndex hj i⟩)
    (torusNb : Fin n → X) (pairNb : Fin n → ℤ → X)
    (htorus : ∀ j, len j = 0 → T.Adj x (torusNb j) ∧ ∀ z,
      (e z : O) • torusNb j = torusNb j ↔
        ∃ k, φ k ∈ (peripheralSubgroup j).map (MulAut.conj (y j)).toMonoidHom ∧
          z = MirrorGroup.incl H k)
    (hpair : ∀ j (hj : 0 < len j), full j = false → ∀ i, T.Adj x (pairNb j i) ∧ ∀ z,
      (e z : O) • pairNb j i = pairNb j i ↔ z ∈ Subgroup.closure
        {MirrorGroup.incl H (φ.symm fibre),
          MirrorGroup.incl H (h j i) * MirrorGroup.mirror H (ρ j hj i) *
            (MirrorGroup.incl H (h j i))⁻¹,
          MirrorGroup.incl H (h j (i + 1)) * MirrorGroup.mirror H (ρ j hj (i + 1)) *
            (MirrorGroup.incl H (h j (i + 1)))⁻¹})
    (hper : ∀ j i, 0 < len j → full j = false →
      ∃ z, (e z : O) • pairNb j i = pairNb j (i + len j))
    (hinjT : ∀ j j', len j = 0 → len j' = 0 →
      ∀ z, (e z : O) • torusNb j = torusNb j' → j = j')
    (hinjP : ∀ j j', 0 < len j → 0 < len j' → full j = false → full j' = false →
      ∀ i i' z, (e z : O) • pairNb j i = pairNb j' i' → j = j' ∧ (len j : ℤ) ∣ i - i')
    (hne : ∀ j j', len j = 0 → 0 < len j' → full j' = false →
      ∀ i z, (e z : O) • torusNb j ≠ pairNb j' i)
    (hcover : ∀ w, T.Adj x w → (∃ j, len j = 0 ∧ ∃ z, (e z : O) • torusNb j = w) ∨
      ∃ j i, 0 < len j ∧ full j = false ∧ ∃ z, (e z : O) • pairNb j i = w) :
    ∃ M : VertexModel T χ x, IsVerticalKindModel M ∧
      M.fibreVal = (e (MirrorGroup.incl H (φ.symm fibre)) : O) ∧
      ∀ small : Prop, ¬ small → IsStandardVertex { M.vertex with ends := M.glued } small := by
  obtain ⟨Ψ, hΨi, hΨr, hΨp⟩ := exists_verticalIso_of_regions φ y a τ h hτ hh ρ hρ hρs hH
  -- the neighbours of a chain up to its period
  have hstep : ∀ j, 0 < len j → full j = false → ∀ (q i : ℤ),
      ∃ z, (e z : O) • pairNb j i = pairNb j (i + q * len j) := by
    intro j hj hf q
    induction q using Int.induction_on with
    | zero => exact fun i => ⟨1, by simp⟩
    | succ m ih =>
      intro i
      obtain ⟨z, hz⟩ := ih i
      obtain ⟨z', hz'⟩ := hper j (i + m * len j) hj hf
      exact ⟨z' * z, by rw [map_mul, Subgroup.coe_mul, mul_smul, hz, hz', add_mul, one_mul,
        add_assoc]⟩
    | pred m ih =>
      intro i
      obtain ⟨z, hz⟩ := ih i
      obtain ⟨z', hz'⟩ := hper j (i + (-(m : ℤ) - 1) * len j) hj hf
      rw [show i + (-(m : ℤ) - 1) * len j + len j = i + -(m : ℤ) * len j by ring, ← hz] at hz'
      refine ⟨z'⁻¹ * z, ?_⟩
      rw [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_eq_iff]
      exact hz'.symm
  set e' : VerticalGroup ε g α β full len ≃* stabilizer O x := Ψ.symm.trans e with he'
  let pairEdge : (Σ j, Fin (len j)) → X := fun p =>
    pairNb p.1 (endShift (a p.1) 0 ((p.2 : ℕ) : ℤ))
  obtain ⟨c, M, ψ, -, hmodel, hfib, hval, hnd, hglued, hstd⟩ :=
    exists_vertexModel_of_shape (T := T) (χ := χ) hs e'
      (fun b => by rw [he', MulEquiv.trans_apply, he, ← hΨp, Ψ.apply_symm_apply])
      torusNb pairEdge
      (fun j hj => ⟨(htorus j hj).1, vIncl (y j), fun b => by
        rw [he', MulEquiv.trans_apply, (htorus j hj).2, range_verticalTorusEnd]
        simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        constructor
        · rintro ⟨k, ⟨u, hu, huk⟩, hb⟩
          refine ⟨u, hu, ?_⟩
          rw [Ψ.symm_apply_eq.1 hb, hΨi, ← huk, map_mul, map_mul, map_inv]
          group
        · rintro ⟨u, hu, hb⟩
          refine ⟨φ.symm (y j * u * (y j)⁻¹), ?_, ?_⟩
          · exact ⟨u, hu, (φ.apply_symm_apply _).symm⟩
          · rw [Ψ.symm_apply_eq, hΨi, φ.apply_symm_apply, map_mul, map_mul, map_inv, hb]
            group⟩)
      (fun ⟨j, k⟩ hf => ⟨(hpair j k.pos hf _).1, by
        obtain ⟨z₀, hz₀⟩ := exists_map_pair_eq Ψ.toMonoidHom
          (t := MirrorGroup.incl H (φ.symm fibre)) (Or.inl (by simp [hΨi])) k.pos (y j) (a j)
          (fun i => MirrorGroup.incl H (h j i) * MirrorGroup.mirror H (ρ j k.pos i) *
            (MirrorGroup.incl H (h j i))⁻¹) (fun i => hΨr j k.pos i)
          (endShift (a j) 0 ((k : ℕ) : ℤ))
        rw [endShift_zero_endShift_zero, chainIndex_natCast] at hz₀
        refine ⟨z₀, fun b => ?_⟩
        rw [he', MulEquiv.trans_apply, (hpair j k.pos hf _).2,
          ← Subgroup.mem_map_equiv (f := Ψ)]
        refine (SetLike.ext_iff.1 hz₀ b).trans ?_
        rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]⟩)
      (fun j j' hj hj' b hb => hinjT j j' hj hj' _ hb)
      (fun ⟨j, k⟩ ⟨j', k'⟩ hf hf' b hb => by
        obtain ⟨rfl, hd⟩ := hinjP j j' k.pos k'.pos hf hf' _ _ _ hb
        have hd' := dvd_endShift_zero_sub (a j) hd
        rw [endShift_zero_endShift_zero, endShift_zero_endShift_zero] at hd'
        have hk := chainIndex_eq_of_dvd k.pos hd'
        rw [chainIndex_natCast, chainIndex_natCast] at hk
        exact congrArg (Sigma.mk j) hk.symm)
      (fun j p hj hp b hb => hne j p.1 hj p.2.pos hp _ _ hb)
      fun w hw => by
        rcases hcover w hw with ⟨j, hj, z, hz⟩ | ⟨j, i, hj, hf, z, hz⟩
        · exact Or.inl ⟨j, hj, Ψ z, by rwa [he', MulEquiv.trans_apply, Ψ.symm_apply_apply]⟩
        · set k := chainIndex hj (endShift (a j) 0 i) with hk
          obtain ⟨q, hq⟩ : (len j : ℤ) ∣ i - endShift (a j) 0 ((k : ℕ) : ℤ) := by
            have hd : (len j : ℤ) ∣ endShift (a j) 0 i - ((k : ℕ) : ℤ) := by
              rw [hk, coe_chainIndex]
              exact Int.dvd_self_sub_emod
            have := dvd_endShift_zero_sub (a j) hd
            rwa [endShift_zero_endShift_zero] at this
          obtain ⟨z', hz'⟩ := hstep j hj hf q (endShift (a j) 0 ((k : ℕ) : ℤ))
          rw [show endShift (a j) 0 ((k : ℕ) : ℤ) + q * len j = i by linear_combination -hq]
            at hz'
          refine Or.inr ⟨⟨j, k⟩, hf, Ψ (z * z'), ?_⟩
          rw [he', MulEquiv.trans_apply, Ψ.symm_apply_apply, map_mul, Subgroup.coe_mul, mul_smul,
            hz', hz]
  refine ⟨M, ⟨c, ψ, hmodel, hfib, hnd, hglued⟩, ?_, hstd⟩
  rw [hval, he', MulEquiv.trans_apply, show Ψ.symm (vIncl fibre) =
    MirrorGroup.incl H (φ.symm fibre) from Ψ.symm_apply_eq.2 (by rw [hΨi, φ.apply_symm_apply])]

end LowDimensionalTopology.Refuter
