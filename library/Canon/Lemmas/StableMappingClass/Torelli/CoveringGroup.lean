/-
A group acting on the symplectic lattice, seen through the stabiliser of a vector.
-/
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.Standard
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.Stabiliser
import Mathlib.GroupTheory.Coset.Basic

/-!
# Groups over the symplectic group

Let a group act by isometries on the standard lattice, `σ` turn the hyperbolic pair `a`, `b` by a
quarter, and let the subgroup `L` fix `a`, reach every partner of `a`, be kept by `σ` where it
fixes `b`, and close the small triangles at `a`.  If `L` and `σ` generate, the cosets of `L` cover
the graph of primitive vectors, so `L` is the whole stabiliser of `a` and the action is transitive
on primitive vectors.

## Main results

* `StableMappingClass.Unimodular.CoverData.mem_of_apply_eq`
* `StableMappingClass.Unimodular.CoverData.exists_apply_eq`
-/

open Surface.Johnson

noncomputable section

namespace StableMappingClass.Unimodular

universe u

variable {g : ℕ} {G : Type u} [Group G]

/-- An isometry carries small triangles to small triangles. -/
theorem IsSmallTriangle.map {V : Type*} [AddCommGroup V] {ω : LinearMap.BilinForm ℤ V}
    {A : V ≃ₗ[ℤ] V} (hA : A ∈ isometries ω) {x y z : V} (ht : IsSmallTriangle ω x y z) :
    IsSmallTriangle ω (A x) (A y) (A z) := by
  obtain ⟨h₁, h₂, h₃, s, t, r, hz, hx, hy, hr⟩ := ht
  refine ⟨?_, ?_, ?_, s, t, A r, by rw [hz]; simp, by rw [hA, hx], by rw [hA, hy], ?_⟩
  · simpa [Adj, hA x y] using h₁
  · simpa [Adj, hA y z] using h₂
  · simpa [Adj, hA x z] using h₃
  · rcases hr with rfl | ⟨w, hw⟩
    · exact Or.inl (map_zero A)
    · exact Or.inr ⟨A w, by rw [hA, hw]⟩

/-- The hypotheses on a group acting on the standard lattice, an element `σ` and a subgroup `L`
that make the cosets of `L` a covering of the unimodular graph. -/
structure CoverData (ρ : G →* (Homology g ≃ₗ[ℤ] Homology g)) (a b : Homology g) (σ : G)
    (L : Subgroup G) : Prop where
  isometry : ∀ φ, ρ φ ∈ isometries (form (g := g))
  pairing : form a b = 1
  turn_a : ρ σ a = b
  turn_b : ρ σ b = -a
  fixes : ∀ l ∈ L, ρ l a = a
  generates : Subgroup.closure ((L : Set G) ∪ {σ}) = ⊤
  keeps : ∀ l ∈ L, ρ l b = b → σ * l * σ⁻¹ ∈ L ∧ σ⁻¹ * l * σ ∈ L
  realises : ∀ (k : ℤ) (r : Homology g), form a r = 0 → form b r = 0 →
    ∃ l ∈ L, ρ l b = b + k • a + r
  triangle : ∀ e e' t : ℤ, (e = 1 ∨ e = -1) → (e' = 1 ∨ e' = -1) → (t = 1 ∨ t = -1) →
    ∀ r, form a r = 0 → form b r = 0 → (r = 0 ∨ IsPrimitive form r) →
      ∃ l ∈ L, ρ l (e' • b) = e' • b + t • a + r ∧
        ∃ l₁ ∈ L, ∃ l₂ ∈ L, σ ^ (-e) * l * σ ^ e' = l₁ * σ * l₂ ∨
          σ ^ (-e) * l * σ ^ e' = l₁ * σ⁻¹ * l₂

namespace CoverData

variable {ρ : G →* (Homology g ≃ₗ[ℤ] Homology g)} {a b : Homology g} {σ : G} {L : Subgroup G}
  (D : CoverData ρ a b σ L)
include D

/-- The genus is positive. -/
theorem one_le : 1 ≤ g := by
  by_contra hg
  obtain rfl : g = 0 := by omega
  have := D.pairing
  rw [Subsingleton.elim a 0] at this
  simp at this

/-- A power of `σ` with exponent `1` or `-1` moves `a` to that multiple of `b`. -/
theorem zpow_apply {e : ℤ} (he : e = 1 ∨ e = -1) : ρ (σ ^ e) a = e • b := by
  rcases he with rfl | rfl
  · simp [D.turn_a]
  · rw [zpow_neg_one, map_inv, neg_one_zsmul]
    show (ρ σ).symm a = -b
    rw [LinearEquiv.symm_apply_eq, map_neg, D.turn_b, neg_neg]

/-- The first vertices of two steps from the coset of `L` agree when their images do. -/
theorem step_unique {e e' : ℤ} (he : e = 1 ∨ e = -1) (he' : e' = 1 ∨ e' = -1) {l l' : G}
    (hl : l ∈ L) (hl' : l' ∈ L) (himg : ρ l (e • b) = ρ l' (e' • b)) :
    e = e' ∧ (l * σ ^ e)⁻¹ * (l' * σ ^ e') ∈ L := by
  have key : ∀ l ∈ L, ∀ c : ℤ, form a (ρ l (c • b)) = c := fun l hl c => by
    conv_lhs => rw [← D.fixes l hl, D.isometry l]
    simp [D.pairing]
  have hee : e = e' := by rw [← key l hl e, himg, key l' hl' e']
  subst hee
  refine ⟨rfl, ?_⟩
  have hm : l⁻¹ * l' ∈ L := mul_mem (inv_mem hl) hl'
  have hb : ρ (l⁻¹ * l') b = b := by
    have : ρ l b = ρ l' b := by rcases he with rfl | rfl <;> simpa using himg
    rw [map_mul, map_inv, LinearEquiv.mul_apply, ← this]
    exact (ρ l).symm_apply_apply b
  obtain ⟨h₁, h₂⟩ := D.keeps _ hm hb
  rcases he with rfl | rfl
  · simpa [mul_assoc] using h₂
  · simpa [mul_assoc] using h₁

/-- A partner of `a` is the image of `b` or `-b` under `L`. -/
theorem exists_partner {w : Homology g} (hw : Adj form a w) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∃ l ∈ L, ρ l (e • b) = w := by
  have h := isLattice_form g
  set e := form a w with he
  have he' : e = 1 ∨ e = -1 := hw
  set k := form (e • w - b) b with hk
  set r := e • w - b - k • a with hr
  have har : form a r = 0 := by
    rcases he' with e' | e' <;> simp [hr, h.alt, D.pairing, ← he, e']
  have hbr : form b r = 0 := by
    simp only [hr, map_sub, map_zsmul, smul_eq_mul, h.alt, h.swap a b, D.pairing, hk,
      LinearMap.sub_apply, LinearMap.smul_apply, h.swap b w]
    ring
  obtain ⟨l, hl, hlb⟩ := D.realises k r har hbr
  refine ⟨e, he', l, hl, ?_⟩
  rw [map_zsmul, hlb]
  rcases he' with e' | e' <;> simp [hr, e']

/-- The image of the coset of `φ`. -/
def vertex (φ : G ⧸ L) : Homology g :=
  Quotient.liftOn' φ (fun φ => ρ φ a) fun φ ψ h => by
    have := D.fixes _ (QuotientGroup.leftRel_apply.1 h)
    rw [map_mul, map_inv, LinearEquiv.mul_apply] at this
    exact ((ρ φ).symm_apply_eq.1 this).symm

/-- The image of a coset in terms of a representative. -/
theorem vertex_mk (φ : G) : D.vertex (QuotientGroup.mk φ) = ρ φ a := rfl

omit D in
/-- Two cosets are joined when representatives differ by `σ` or its inverse. -/
def Joined (σ : G) (x y : G ⧸ L) : Prop :=
  ∃ (φ : G) (e : ℤ), (e = 1 ∨ e = -1) ∧ x = QuotientGroup.mk φ ∧
    y = QuotientGroup.mk (φ * σ ^ e)

omit D in
/-- Joining is symmetric. -/
theorem joined_symm {x y : G ⧸ L} (h : Joined σ x y) : Joined σ y x := by
  obtain ⟨φ, e, he, rfl, rfl⟩ := h
  exact ⟨φ * σ ^ e, -e, by omega, rfl, by group⟩

/-- The map from cosets to primitive vectors is injective. -/
theorem vertex_injective : Function.Injective D.vertex := by
  have h := isLattice_form g
  refine injective_of_covering_form D.one_le D.vertex (Joined σ)
    (fun _ _ => joined_symm) ?_ ?_ ?_ ?_
  · rintro x y ⟨φ, e, he, rfl, rfl⟩
    rw [D.vertex_mk, D.vertex_mk, map_mul, LinearEquiv.mul_apply, D.zpow_apply he, Adj,
      D.isometry φ, map_zsmul, D.pairing]
    simpa using he
  · intro x w hxw
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective x
    rw [D.vertex_mk] at hxw
    obtain ⟨e, he, l, hl, hw⟩ := D.exists_partner (w := (ρ φ).symm w) (by
      rw [Adj, ← D.isometry φ, LinearEquiv.apply_symm_apply]; exact hxw)
    refine ⟨QuotientGroup.mk (φ * l * σ ^ e), ⟨⟨φ * l, e, he, ?_, rfl⟩, ?_⟩, ?_⟩
    · exact QuotientGroup.eq.2 (by simpa [← mul_assoc] using hl)
    · rw [D.vertex_mk, map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply,
        D.zpow_apply he, hw, LinearEquiv.apply_symm_apply]
    · rintro y ⟨⟨ψ, e', he', hψ, rfl⟩, hy⟩
      obtain ⟨l', hl', rfl⟩ : ∃ l' ∈ L, ψ = φ * l' :=
        ⟨φ⁻¹ * ψ, QuotientGroup.eq.1 hψ, by group⟩
      rw [D.vertex_mk, map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply,
        D.zpow_apply he', ← LinearEquiv.eq_symm_apply] at hy
      refine (QuotientGroup.eq.2 ?_).symm
      have := (D.step_unique he he' hl hl' (hw.trans hy.symm)).2
      simpa [mul_assoc] using this
  · intro x y z hxy hyz htri
    obtain ⟨ψ, e₀, he₀, rfl, rfl⟩ := joined_symm hxy
    obtain ⟨ψ', e', he', hψ, rfl⟩ := hyz
    obtain ⟨l, hl, rfl⟩ : ∃ l ∈ L, ψ' = ψ * l :=
      ⟨ψ⁻¹ * ψ', QuotientGroup.eq.1 hψ, by group⟩
    simp only [D.vertex_mk, map_mul, LinearEquiv.mul_apply, D.zpow_apply he₀,
      D.zpow_apply he'] at htri
    have ht : IsSmallTriangle form (e₀ • b) a (ρ l (e' • b)) := by
      have := htri.map (inv_mem (D.isometry ψ))
      simpa [LinearEquiv.coe_inv] using this
    obtain ⟨-, -, h13, s, t, r, hw, hbr', har, hr⟩ := ht
    have hbr : form b r = 0 := by rcases he₀ with rfl | rfl <;> simpa using hbr'
    have hse : s * e₀ = e' := by
      have hw' := congrArg (form a) hw
      conv at hw' =>
        lhs
        rw [← D.fixes l hl, D.isometry l]
      simpa [h.alt, D.pairing, har, eq_comm] using hw'
    have ht1 : t = 1 ∨ t = -1 := by
      rw [hw] at h13
      rcases h13 with e | e <;> rcases he₀ with rfl | rfl <;>
        simp [h.alt, h.swap a b, D.pairing, hbr] at e <;> omega
    obtain ⟨l', hl', himg, l₁, h₁, l₂, h₂, hcase⟩ :=
      D.triangle e₀ e' t he₀ he' ht1 r har hbr hr
    have himg' : ρ l' (e' • b) = ρ l (e' • b) := by
      rw [himg, hw, smul_smul, hse]
    obtain ⟨-, hm⟩ := D.step_unique he' he' hl' hl himg'
    set m := (l' * σ ^ e')⁻¹ * (l * σ ^ e') with hmdef
    have hl12 : σ ^ (-e₀) * l * σ ^ e' = l₁ * σ * (l₂ * m) ∨
        σ ^ (-e₀) * l * σ ^ e' = l₁ * σ⁻¹ * (l₂ * m) := by
      refine hcase.imp (fun hc => ?_) fun hc => ?_ <;>
      · rw [← mul_assoc _ l₂, ← hc, hmdef]; group
    rcases hl12 with hc | hc
    · refine ⟨ψ * σ ^ e₀ * l₁, 1, Or.inl rfl, ?_, ?_⟩
      · exact QuotientGroup.eq.2 (by simpa [← mul_assoc] using h₁)
      · refine (QuotientGroup.eq.2 ?_).symm
        have : (ψ * σ ^ e₀ * l₁ * σ ^ (1 : ℤ))⁻¹ * (ψ * l * σ ^ e') =
            σ⁻¹ * l₁⁻¹ * (σ ^ (-e₀) * l * σ ^ e') := by group
        rw [this, hc, show σ⁻¹ * l₁⁻¹ * (l₁ * σ * (l₂ * m)) = l₂ * m by group]
        exact mul_mem h₂ hm
    · refine ⟨ψ * σ ^ e₀ * l₁, -1, Or.inr rfl, ?_, ?_⟩
      · exact QuotientGroup.eq.2 (by simpa [← mul_assoc] using h₁)
      · refine (QuotientGroup.eq.2 ?_).symm
        have : (ψ * σ ^ e₀ * l₁ * σ ^ (-1 : ℤ))⁻¹ * (ψ * l * σ ^ e') =
            σ * l₁⁻¹ * (σ ^ (-e₀) * l * σ ^ e') := by group
        rw [this, hc, show σ * l₁⁻¹ * (l₁ * σ⁻¹ * (l₂ * m)) = l₂ * m by group]
        exact mul_mem h₂ hm
  · have translate : ∀ (φ : G) {x y : G ⧸ L}, Relation.ReflTransGen (Joined σ) x y →
        Relation.ReflTransGen (Joined σ) (φ • x) (φ • y) := fun φ => fun hxy =>
      hxy.lift _ fun x y h => by
      obtain ⟨ψ, e, he, rfl, rfl⟩ := h
      exact ⟨φ * ψ, e, he, rfl, congrArg QuotientGroup.mk (mul_assoc φ ψ _).symm⟩
    have back : ∀ {x y : G ⧸ L}, Relation.ReflTransGen (Joined σ) x y →
        Relation.ReflTransGen (Joined σ) y x := fun hxy => by
      induction hxy with
      | refl => exact .refl
      | tail _ hyz ih => exact ih.head (joined_symm hyz)
    have all : ∀ φ : G, Relation.ReflTransGen (Joined σ) (QuotientGroup.mk 1 : G ⧸ L)
        (QuotientGroup.mk φ) := fun φ => by
      have hφ : φ ∈ Subgroup.closure ((L : Set G) ∪ {σ}) := D.generates ▸ Subgroup.mem_top φ
      induction hφ using Subgroup.closure_induction with
      | mem φ hφ =>
        rcases hφ with hl | rfl
        · rw [show (QuotientGroup.mk φ : G ⧸ L) = QuotientGroup.mk 1 from
            QuotientGroup.eq.2 (by simpa using hl)]
        · exact .single ⟨1, 1, Or.inl rfl, rfl, by simp⟩
      | one => exact .refl
      | mul φ ψ _ _ hφ hψ =>
        refine hφ.trans ?_
        simpa using translate φ hψ
      | inv φ _ hφ => simpa using back (translate φ⁻¹ hφ)
    intro x y
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨ψ, rfl⟩ := QuotientGroup.mk_surjective y
    exact (back (all φ)).trans (all ψ)

/-- **The stabiliser of `a` is `L`.** -/
theorem mem_of_apply_eq {φ : G} (hφ : ρ φ a = a) : φ ∈ L := by
  have : D.vertex (QuotientGroup.mk φ) = D.vertex (QuotientGroup.mk 1) := by
    simp [D.vertex_mk, hφ]
  simpa using QuotientGroup.eq.1 (D.vertex_injective this).symm

/-- **The group is transitive on primitive vectors.** -/
theorem exists_apply_eq {x : Homology g} (hx : IsPrimitive form x) : ∃ φ, ρ φ a = x := by
  induction reachable_form D.one_le ⟨b, D.pairing⟩ hx with
  | refl => exact ⟨1, by simp⟩
  | @tail y z _ hyz ih =>
    obtain ⟨φ, rfl⟩ := ih hyz.isPrimitive
    obtain ⟨e, he, l, hl, hw⟩ := D.exists_partner (w := (ρ φ).symm z) (by
      rw [Adj, ← D.isometry φ, LinearEquiv.apply_symm_apply]; exact hyz)
    refine ⟨φ * l * σ ^ e, ?_⟩
    rw [map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply, D.zpow_apply he, hw,
      LinearEquiv.apply_symm_apply]

end CoverData

end StableMappingClass.Unimodular
