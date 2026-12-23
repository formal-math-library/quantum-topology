/-
Twisting a path transport by elements of a commutative normal subgroup.
-/
import Canon.Lemmas.Covering.TransportGluing
import Canon.Lemmas.FiniteGauge.HolonomyCount
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.KillsLoop

/-!
# Twisted path transports

A space is covered by two open sets `U` and `V`, a path transport `τ` takes on the paths of `U`
values in a commutative subgroup, and a second transport with values in this subgroup is trivial on
the paths of `V`.  Then the product of the two on `U` and `τ` on `V` fit together.

## Main results

* `StatementNotions.NullType.exists_twist`: the twisted transport.
* `StatementNotions.NullType.toFun_eq_mul_of_parts`: its value on a path that leaves `U` once.
* `StatementNotions.NullType.killsLoop_holonomyHom_iff`: the holonomy kills a free loop exactly when
  the transport round the loop is trivial.
* `StatementNotions.NullType.windingTransport`: the transport of a family of circle-valued functions.
-/

open Set FundamentalGroup

noncomputable section

namespace StatementNotions.NullType

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]

/-! ### Holonomy and free loops -/

/-- The holonomy of a path transport on a representative of a free loop is conjugate to the inverse
of the transport round the loop. -/
theorem exists_holonomyHom_eq_of_representsLoop (τ : PathTransport X G) {x₀ : X}
    {g : FundamentalGroup X x₀} {ℓ : C(Circle, X)} (hg : RepresentsLoop g ℓ) :
    ∃ a : G, τ.holonomyHom x₀ g = a * (τ.toFun (circleLoop ℓ))⁻¹ * a⁻¹ := by
  obtain ⟨q, hq⟩ := hg
  have key : g = fromPath (Path.Homotopic.Quotient.mk
      (q.trans ((circleLoop ℓ).trans q.symm))) := by
    apply (fundamentalGroupMulEquivOfPath q).injective
    rw [hq]
    show Path.Homotopic.Quotient.mk (circleLoop ℓ) = (Path.Homotopic.Quotient.mk q).symm.trans
      (((Path.Homotopic.Quotient.mk q).trans ((Path.Homotopic.Quotient.mk (circleLoop ℓ)).trans
        (Path.Homotopic.Quotient.mk q).symm)).trans (Path.Homotopic.Quotient.mk q))
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  refine ⟨τ.toFun q, ?_⟩
  rw [key, PathTransport.holonomyHom_mk, τ.map_trans, τ.map_trans, PathTransport.toFun_symm]
  group

/-- The holonomy of a path transport kills a free loop exactly when the transport round the loop is
trivial. -/
theorem killsLoop_holonomyHom_iff [PathConnectedSpace X] (τ : PathTransport X G) {x₀ : X}
    {ℓ : C(Circle, X)} : KillsLoop (τ.holonomyHom x₀) ℓ ↔ τ.toFun (circleLoop ℓ) = 1 := by
  obtain ⟨g, hg⟩ := exists_representsLoop x₀ ℓ
  obtain ⟨a, ha⟩ := exists_holonomyHom_eq_of_representsLoop τ hg
  constructor
  · intro h
    rw [h g hg] at ha
    have h1 : (τ.toFun (circleLoop ℓ))⁻¹ = a⁻¹ * 1 * a := by rw [ha]; group
    simpa using h1
  · intro h
    exact KillsLoop.of_representsLoop hg (by rw [ha, h]; group)

/-! ### The transport of circle-valued functions -/

/-- There is a path transport on the circle with values in the integers whose value round a free
loop is the degree of the loop. -/
theorem exists_circleTransport : ∃ ω : PathTransport Circle (Multiplicative ℤ),
    ∀ f : C(Circle, Circle), ω.toFun (circleLoop f) = Multiplicative.ofAdd (Circle.degree f) := by
  obtain ⟨ω, hω⟩ := PathTransport.exists_holonomyHom_eq (1 : Circle)
    ((Circle.fundamentalGroupEquiv 1).toMonoidHom)⁻¹
  refine ⟨ω, fun f => ?_⟩
  obtain ⟨g, hg⟩ := exists_representsLoop (1 : Circle) f
  obtain ⟨a, ha⟩ := exists_holonomyHom_eq_of_representsLoop ω hg
  have h1 : Circle.fundamentalGroupEquiv 1 g = Multiplicative.ofAdd (Circle.degree f) :=
    (Circle.representsLoop_iff f g).1 hg
  rw [hω, mul_comm a, mul_inv_cancel_right, MonoidHom.inv_apply, inv_inj] at ha
  exact ha.symm.trans h1

variable {A : Type*} [CommGroup A] {ι : Type*} [Fintype ι]

/-- The path transport of a family of circle-valued functions `Φ i` and of elements `a i` of a
commutative group: on a loop it is the product of the powers of the `a i` by the winding numbers of
the `Φ i`. -/
def windingTransport (a : ι → A) (Φ : ι → C(X, Circle)) : PathTransport X A where
  toFun p := ∏ i, a i ^ (exists_circleTransport.choose.toFun (p.map (Φ i).continuous)).toAdd
  map_trans p q := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Path.map_trans, PathTransport.map_trans, toAdd_mul, zpow_add]
  map_homotopic h := Finset.prod_congr rfl fun i _ => by
    rw [PathTransport.map_homotopic _ (h.map (Φ i))]

/-- The value of the transport round a free loop. -/
theorem windingTransport_circleLoop (a : ι → A) (Φ : ι → C(X, Circle)) (ℓ : C(Circle, X)) :
    (windingTransport a Φ).toFun (circleLoop ℓ) =
      ∏ i, a i ^ Circle.degree ((Φ i).comp ℓ) := by
  refine Finset.prod_congr rfl fun i _ => congrArg (a i ^ ·) (congrArg Multiplicative.toAdd ?_)
  exact (PathTransport.toFun_congr _ _ _ fun _ => rfl).trans
    (exists_circleTransport.choose_spec ((Φ i).comp ℓ))

/-- The transport is trivial on a path on which all functions are `1`. -/
theorem windingTransport_eq_one (a : ι → A) (Φ : ι → C(X, Circle)) {x y : X} (p : Path x y)
    (h : ∀ i t, Φ i (p t) = 1) : (windingTransport a Φ).toFun p = 1 := by
  refine Finset.prod_eq_one fun i _ => ?_
  rw [PathTransport.toFun_congr _ _ (Path.refl 1) (h i), PathTransport.map_refl, toAdd_one,
    zpow_zero]

/-! ### The twisted transport -/

variable {B : Subgroup G} {U V : Set X}

/-- **Twisting a path transport.**  Let `U` and `V` be open sets that cover the space, let the
transport `τ` take values in the commutative subgroup `B` on the paths of `U`, and let `c` be a
transport with values in `B` that is trivial on the paths of `V`.  Then there is a transport which
is `τ * c` on the paths of `U` and `τ` on the paths of `V`. -/
theorem exists_twist (hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (τ c : PathTransport X G)
    (hτ : ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ U) → τ.toFun p ∈ B)
    (hc : ∀ {x y : X} (p : Path x y), c.toFun p ∈ B)
    (hcV : ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ V) → c.toFun p = 1) :
    ∃ ρ : PathTransport X G,
      (∀ {x y : X} (p : Path x y), (∀ t, p t ∈ U) → ρ.toFun p = τ.toFun p * c.toFun p) ∧
      ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ V) → ρ.toFun p = τ.toFun p := by
  let ρU : PathTransport U G :=
    { toFun := fun p => τ.toFun (p.map continuous_subtype_val) *
        c.toFun (p.map continuous_subtype_val)
      map_trans := fun p q => by
        rw [Path.map_trans, τ.map_trans, c.map_trans, mul_assoc, mul_assoc,
          ← mul_assoc (τ.toFun (q.map _)), ← mul_assoc (c.toFun (p.map _)),
          hB _ (hτ (q.map continuous_subtype_val) fun t => (q t).2) _ (hc _)]
      map_homotopic := fun h => by
        rw [τ.map_homotopic (h.map ⟨_, continuous_subtype_val⟩),
          c.map_homotopic (h.map ⟨_, continuous_subtype_val⟩)] }
  obtain ⟨ρ, ⟨h1, h2⟩, -⟩ := PathTransport.existsUnique_of_isOpen_union hU hV hUV ρU
    (τ.comap ⟨Subtype.val, continuous_subtype_val⟩) fun p hp hp' => by
      show τ.toFun ((p.subtypeMk hp).map continuous_subtype_val) *
        c.toFun ((p.subtypeMk hp).map continuous_subtype_val) =
          τ.toFun ((p.subtypeMk hp').map continuous_subtype_val)
      rw [hcV ((p.subtypeMk hp).map continuous_subtype_val) fun t => hp' t, mul_one]
      exact τ.toFun_congr _ _ fun _ => rfl
  refine ⟨ρ, fun p hp => ?_, fun p hp => ?_⟩
  · have h := congrArg (fun θ : PathTransport U G => θ.toFun (p.subtypeMk hp)) h1
    exact (ρ.toFun_congr _ _ fun _ => rfl).trans (h.trans
      (congrArg₂ (· * ·) (τ.toFun_congr _ _ fun _ => rfl) (c.toFun_congr _ _ fun _ => rfl)))
  · have h := congrArg (fun θ : PathTransport V G => θ.toFun (p.subtypeMk hp)) h2
    exact (ρ.toFun_congr _ _ fun _ => rfl).trans (h.trans (τ.toFun_congr _ _ fun _ => rfl))

/-- The twisted transport on a path that starts and ends in `U` and leaves it at most once, within
`V`, if the transport `τ` of the whole path lies in the subgroup. -/
theorem toFun_eq_mul_of_parts (hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) {ρ τ c : PathTransport X G}
    (hτ : ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ U) → τ.toFun p ∈ B)
    (hc : ∀ {x y : X} (p : Path x y), c.toFun p ∈ B)
    (hcV : ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ V) → c.toFun p = 1)
    (hρU : ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ U) → ρ.toFun p = τ.toFun p * c.toFun p)
    (hρV : ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ V) → ρ.toFun p = τ.toFun p)
    {x y : X} (p : Path x y) (hp : τ.toFun p ∈ B) {s t : unitInterval} (hst : s ≤ t)
    (h0 : ∀ r ≤ s, p r ∈ U) (h1 : ∀ r, s ≤ r → r ≤ t → p r ∈ V) (h2 : ∀ r, t ≤ r → p r ∈ U) :
    ρ.toFun p = τ.toFun p * c.toFun p := by
  have hsub : ∀ {a b : unitInterval} {W : Set X}, a ≤ b → (∀ r, a ≤ r → r ≤ b → p r ∈ W) →
      ∀ r, p.subpath a b r ∈ W := by
    intro a b W hab hW r
    have hr := mem_range_self (f := p.subpath a b) r
    rw [Path.range_subpath_of_le p a b hab] at hr
    obtain ⟨r', hr', e⟩ := hr
    exact e ▸ hW r' hr'.1 hr'.2
  have hsplit : ∀ θ : PathTransport X G, θ.toFun p =
      θ.toFun (p.subpath 0 s) * (θ.toFun (p.subpath s t) * θ.toFun (p.subpath t 1)) := fun θ => by
    rw [θ.map_subpath_mul, θ.map_subpath_mul, Path.subpath_zero_one, θ.map_cast]
  have u0 := hsub (W := U) (a := 0) (b := s) bot_le fun r _ hr => h0 r hr
  have u1 := hsub (W := V) hst h1
  have u2 := hsub (W := U) (a := t) (b := 1) le_top fun r hr _ => h2 r hr
  have hB2 : τ.toFun (p.subpath s t) * τ.toFun (p.subpath t 1) ∈ B := by
    rw [hsplit τ] at hp
    exact (B.mul_mem_cancel_left (hτ _ u0)).1 hp
  have e := hB _ (hc (p.subpath 0 s)) _ hB2
  rw [hsplit ρ, hρU _ u0, hρV _ u1, hρU _ u2, hsplit τ, hsplit c, hcV _ u1, one_mul]
  calc _ = τ.toFun (p.subpath 0 s) * (c.toFun (p.subpath 0 s) *
        (τ.toFun (p.subpath s t) * τ.toFun (p.subpath t 1))) * c.toFun (p.subpath t 1) := by
        simp only [mul_assoc]
    _ = _ := by
        rw [e]
        simp only [mul_assoc]

end StatementNotions.NullType

end
