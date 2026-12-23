/-
The translations of a class of flat coordinates and the group of their surface.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.CommutingWalls
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.LiftClasses

/-!
# Classes and the group of the surface

In the lift of flat coordinates a translation keeps the class of a flag exactly when it is, moved
to the place of the flag, the value of a loop of the surface at the point of the flag.  When the
coordinates develop the loops have different values, so for a torus the translations that keep a
class form a free abelian group of rank two.  Connected coordinates are carried by every group
that holds the translations keeping one class.

## Main results

* `LowDimensionalTopology.Tower.wallSetoid_translate_iff`: translations of a class are loops.
* `LowDimensionalTopology.Tower.exists_classGroup`: **the group of a class of a developing torus**.
* `LowDimensionalTopology.Tower.Carried.isCarried_of_keeping`,
  `LowDimensionalTopology.Tower.isCarried_of_wallKeeping`: connected coordinates are carried by it.
-/

open Set Equiv NormalSurface TetrahedralGluing FlagSurface NormalSurfaces NormalSurfaces.Haken

namespace LowDimensionalTopology.Tower

namespace Carried

variable {Φ G : Type*} [Group G] {r₀ r₁ r₂ : Perm Φ} {shift : Φ → G}

/-- **Connected coordinates are carried by a group that holds the translations keeping one
class.** -/
theorem isCarried_of_keeping [Finite Φ] (hconn : IsConnected r₀ r₁ r₂)
    (h₀ : ∀ φ, r₀ (r₀ φ) = φ) (h₁ : ∀ φ, r₁ (r₁ φ) = φ) {φ₀ : Φ} {t : G} {Λ : Subgroup G}
    (hΛ : ∀ c, liftSetoid r₀ r₁ r₂ shift (φ₀, t) (φ₀, c * t) → c ∈ Λ) :
    IsCarried r₀ r₁ r₂ shift Λ := by
  set L := liftSetoid r₀ r₁ r₂ shift
  have hlift : ∀ φ, ∃ s, L (φ₀, t) (φ, s) := fun φ => by
    let R : Setoid Φ := Setoid.ker fun φ' => ∃ s, L (φ₀, t) (φ', s)
    have hle : flagSetoid r₀ r₁ r₂ ≤ R := flagSetoid_le
      (fun χ => propext ⟨fun ⟨s, hs⟩ => ⟨s, Setoid.trans' L hs (liftSetoid_apply₀ (χ, s))⟩,
        fun ⟨s, hs⟩ => ⟨s, by
          have h := Setoid.trans' L hs (liftSetoid_apply₀ (r₀ χ, s))
          rwa [h₀] at h⟩⟩)
      (fun χ => propext ⟨fun ⟨s, hs⟩ => ⟨s, Setoid.trans' L hs (liftSetoid_apply₁ (χ, s))⟩,
        fun ⟨s, hs⟩ => ⟨s, by
          have h := Setoid.trans' L hs (liftSetoid_apply₁ (r₁ χ, s))
          rwa [h₁] at h⟩⟩)
      fun χ => propext ⟨fun ⟨s, hs⟩ => ⟨s * shift χ, Setoid.trans' L hs (liftSetoid_apply₂ (χ, s))⟩,
        fun ⟨s, hs⟩ => ⟨s * (shift χ)⁻¹, Setoid.trans' L hs (Setoid.symm' L (by
          have h := liftSetoid_apply₂ (r₀ := r₀) (r₁ := r₁) (r₂ := r₂) (shift := shift)
            (χ, s * (shift χ)⁻¹)
          rwa [inv_mul_cancel_right] at h))⟩⟩
    exact (hle (hconn φ₀ φ)).mp ⟨t, Setoid.refl' L _⟩
  choose s hs using hlift
  intro p
  refine ⟨p.2 * (s p.1)⁻¹, Set.range s, Set.finite_range s, fun q hq => ?_⟩
  set k := p.2 * (s p.1)⁻¹ with hk
  have h₀' : L (φ₀, k * t) p := by simpa [hk, mul_assoc] using liftSetoid_translate (hs p.1) k
  have h₁' : L (φ₀, t) (q.1, k⁻¹ * q.2) := by
    simpa [mul_assoc] using liftSetoid_translate (Setoid.trans' L h₀' hq) k⁻¹
  have h₂ : L (q.1, k⁻¹ * q.2) (φ₀, k⁻¹ * q.2 * (s q.1)⁻¹ * t) := by
    simpa [mul_assoc] using
      liftSetoid_translate (Setoid.symm' L (hs q.1)) (k⁻¹ * q.2 * (s q.1)⁻¹)
  exact ⟨_, hΛ _ (Setoid.trans' L h₁' h₂), _, ⟨q.1, rfl⟩, by group⟩

end Carried

variable {τ G : Type} [Group G] [Finite τ] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {x : τ × Fin 10 → ℕ} {V : Set g.space} {T : PathTransport V G}
  {place : (Σ _ : τ, stdSimplex ℝ (Fin 4)) → G} (hx : IsFlatCoordinates g x)
  (hV : flatSurface x g ⊆ V) (hT : FollowsInTetrahedra V T place)
  (hκ' : DiffersByTranslations V place κ) (hκ : ∀ f, κ f * κ (g.partner f) = 1)

include hT hκ' in
/-- **A translation keeps a class exactly when it is the value of a loop of the surface.** -/
theorem wallSetoid_translate_iff (ψ : CellFlag (liftCoordinates G x)) (c : G) :
    Carried.wallSetoid hx.matching hκ ψ (translate c ψ) ↔
      ∃ γ : Path (⟨_, liftedEnd_mem hx hV ψ⟩ : flatSurface x g) ⟨_, liftedEnd_mem hx hV ψ⟩,
        liftedValue place ψ * T.toFun (γ.map (continuous_inclusion hV)) =
          c * liftedValue place ψ := by
  refine ⟨exists_loop_of_wallSetoid_translate hx hV hT hκ' hκ, fun ⟨γ, hγ⟩ => ?_⟩
  obtain ⟨φ, k, rfl⟩ := exists_liftFlag ψ
  refine wallSetoid_of_liftedIn hx hV hT hκ' hκ
    ⟨(γ.map (continuous_inclusion hV)).cast rfl rfl, fun r => (γ r).2, hγ.trans ?_⟩
  show c * (k * _) = c * k * _
  rw [mul_assoc]
  rfl

include hV hT hκ' in
/-- **The translations that keep a class of developing connected flat coordinates of a torus form
a free abelian group of rank two**, the conjugate of the values of the loops. -/
theorem exists_classGroup (hcon : g.IsConnectedCoordinates x)
    (hD : FlagMove.Develops (endPerm x) (sidePerm x) (g.sheetPerm hx.matching)
      fun ψ => κ (ψ.tetrahedron, ψ.face))
    (htorus : Nonempty (flatSurface x g ≃ₜ Circle × Circle))
    (ψ : CellFlag (liftCoordinates G x)) :
    ∃ Λ : Subgroup G, Nonempty (Λ ≃* Multiplicative (ℤ × ℤ)) ∧
      ∀ c, c ∈ Λ ↔ Carried.wallSetoid hx.matching hκ ψ (translate c ψ) := by
  obtain ⟨e⟩ := htorus
  set p : flatSurface x g := ⟨_, liftedEnd_mem hx hV ψ⟩
  set v := liftedValue place ψ
  let i : C(flatSurface x g, V) := ⟨Set.inclusion hV, continuous_inclusion hV⟩
  let val : FundamentalGroup (flatSurface x g) p → G := fun a =>
    Quotient.liftOn (FundamentalGroup.toPath a) (fun γ => v * T.toFun (γ.map i.continuous) * v⁻¹)
      fun γ γ' h => by rw [T.map_homotopic (h.map i)]
  have hval : ∀ γ : Path p p,
      val (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        v * T.toFun (γ.map i.continuous) * v⁻¹ := fun γ => rfl
  have hpath : ∀ a, ∃ γ : Path p p,
      a = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := fun a => by
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)
    exact ⟨γ, hγ.symm⟩
  have hmul : ∀ a b, val (a * b) = val a * val b := fun a b => by
    have hc := commute_of_homeomorph_torus e p a b
    obtain ⟨γ, rfl⟩ := hpath a
    obtain ⟨δ, rfl⟩ := hpath b
    have key : val (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.trans δ))) =
        val (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) *
          val (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) := by
      rw [hval, hval, hval, Path.map_trans, T.map_trans]
      group
    rw [hc.eq]
    exact key
  let hom : FundamentalGroup (flatSurface x g) p →* G := MonoidHom.mk' val hmul
  have hinj : Function.Injective hom := fun a b hab => by
    obtain ⟨γ, rfl⟩ := hpath a
    obtain ⟨δ, rfl⟩ := hpath b
    have heq : (T.comap i).toFun γ = (T.comap i).toFun δ :=
      mul_left_cancel (mul_right_cancel hab)
    exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2
      (homotopic_of_toFun_eq (Retriangulate.hasPieceCoordinates_flatSurface hx) hcon
        (fun t => by simp [hx.octagon]) hx.matching
        (fun t z z' δ' u w ρ hρ => hT t δ' (ρ.map i.continuous) hρ)
        (fun f z hz hin => hκ' f z hz (hV hin)) hD heq))
  let tor : FundamentalGroup (flatSurface x g) p ≃* Multiplicative (ℤ × ℤ) :=
    ((MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective e p)).trans
      ((FundamentalGroup.prodMulEquiv (e p).1 (e p).2).trans
        ((Circle.fundamentalGroupEquiv (e p).1).prodCongr
          (Circle.fundamentalGroupEquiv (e p).2)))).trans
            (MulEquiv.prodMultiplicative ℤ ℤ).symm
  refine ⟨hom.range, ⟨(MonoidHom.ofInjective hinj).symm.trans tor⟩, fun c => ?_⟩
  rw [wallSetoid_translate_iff hx hV hT hκ' hκ]
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨γ, rfl⟩ := hpath a
    exact ⟨γ, by simp [hom, hval, v, p]⟩
  · rintro ⟨γ, hγ⟩
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ), ?_⟩
    show v * T.toFun (γ.map i.continuous) * v⁻¹ = c
    exact mul_inv_eq_iff_eq_mul.2 hγ

/-- **Connected coordinates are carried by a group that holds the translations keeping one class
of lifted flags.** -/
theorem isCarried_of_wallKeeping {n : ℕ} {g : TetrahedralGluing (Fin n)}
    {κ : Fin n × Fin 4 → G} {y : Fin n × Fin 10 → ℕ}
    (hy : ∀ f b, arcSum y f b = arcSum y (g.partner f) (g.vertexMap f b))
    (hκ : ∀ f, κ f * κ (g.partner f) = 1)
    (hconn : IsConnected (endPerm y) (sidePerm y) (g.sheetPerm hy))
    {ψ : CellFlag (liftCoordinates G y)} {Λ : Subgroup G}
    (hΛ : ∀ c, Carried.wallSetoid hy hκ ψ (translate c ψ) → c ∈ Λ) :
    Carried.IsCarried (endPerm y) (sidePerm y) (g.sheetPerm hy)
      (fun φ => κ (φ.tetrahedron, φ.face)) Λ := by
  obtain ⟨φ, k, rfl⟩ := exists_liftFlag ψ
  exact Carried.isCarried_of_keeping hconn (g.isFlagSurface hy).invol₀
    (g.isFlagSurface hy).invol₁ (φ₀ := φ) (t := k) fun c hc => hΛ c
      ((Carried.liftSetoid_iff hκ hy φ φ k (c * k)).1 hc)

end LowDimensionalTopology.Tower
