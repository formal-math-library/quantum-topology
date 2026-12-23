/-
The orientations of nodal surfaces as quotients.
-/
import Canon.Lemmas.Supplements.CellularChains.Orientation
import Canon.Lemmas.Supplements.NodalSurface

/-!
# The orientations of nodal surfaces as quotients

The cochains of a nodal surface relative to its outgoing points are those of its pieces that respect
the nodes.  So the orientations of `Supplements.IsNodalData.orientation` are ones of the surface.

## Main definitions

* `Supplements.IsNodalQuotient`: a surface glued from its pieces.
* `Supplements.IsNodalQuotient.orientation`

## Main results

* `Supplements.IsNodalQuotient.orientation_perm`, `Supplements.IsNodalQuotient.orientation_map`
-/

open Set DetCohomology StatementNotions.OpenModuli

noncomputable section

namespace Supplements

universe u

/-- A bijective map of complexes has an inverse. -/
theorem exists_inverse {M₀ M₁ N₀ N₁ : Type u} [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup N₀]
    [AddCommGroup N₁] {d : M₀ →ₗ[ℤ] M₁} {d' : N₀ →ₗ[ℤ] N₁} (φ : Square d d')
    (h₀ : Function.Bijective φ.φ₀) (h₁ : Function.Bijective φ.φ₁) :
    ∃ χ : Square d' d, φ.comp χ = .id d ∧ χ.comp φ = .id d' := by
  let e₀ := LinearEquiv.ofBijective φ.φ₀ h₀
  let e₁ := LinearEquiv.ofBijective φ.φ₁ h₁
  have hcomm : ∀ n, d (e₀.symm n) = e₁.symm (d' n) := fun n => by
    rw [LinearEquiv.eq_symm_apply]
    exact (φ.comm _).symm.trans (congrArg d' (e₀.apply_symm_apply n))
  refine ⟨⟨e₀.symm, e₁.symm, hcomm⟩, ?_, ?_⟩
  · simp only [Square.comp, Square.id, Square.mk.injEq]
    exact ⟨LinearMap.ext e₀.symm_apply_apply, LinearMap.ext e₁.symm_apply_apply⟩
  · simp only [Square.comp, Square.id, Square.mk.injEq]
    exact ⟨LinearMap.ext e₀.apply_symm_apply, LinearMap.ext e₁.apply_symm_apply⟩

variable {N ι : Type u} [TopologicalSpace N]

/-- The surface is the quotient by the relation `r`, and `A` the set of its outgoing points. -/
structure IsNodalQuotient (pt : ι → Option (N × Option N)) (r : N → N → Prop) (A : Set (Quot r)) :
    Prop where
  rel : ∀ x y, r x y ↔ ∃ i, pt i = some (x, some y)
  mem : ∀ x, x ∈ A ↔ ∃ i z, pt i = some (z, none) ∧ Quot.mk r z = x
  conical : ∀ i z t, pt i = some (z, t) → IsConical z
  conical_partner : ∀ i z q, pt i = some (z, some q) → IsConical q

namespace IsNodalQuotient

variable {pt : ι → Option (N × Option N)} {r : N → N → Prop} {A : Set (Quot r)}
  (hQ : IsNodalQuotient pt r A)
include hQ

theorem finite [Finite ι] : A.Finite := by
  refine (finite_range fun i => (pt i).map fun z => Quot.mk r z.1).preimage
    (Option.some_injective _).injOn |>.subset fun x hx => ?_
  obtain ⟨i, z, hi, rfl⟩ := (hQ.mem x).1 hx
  exact ⟨i, by simp [hi]⟩

/-- The cochains of the surface, read on its pieces. -/
def restrict : Square (relCoboundary A) (nodalCoboundary pt) where
  φ₀ :=
    { toFun := fun f => ⟨f.1 ∘ Quot.mk r, mem_nodalFunctions.2 fun i => by
        rcases h : pt i with _ | ⟨z, _ | q⟩
        · rfl
        · exact (neg_eq_zero.2 (f.2 _ ((hQ.mem _).2 ⟨i, z, h, rfl⟩)))
        · exact sub_eq_zero.2 (congrArg f.1 (Quot.sound ((hQ.rel _ _).2 ⟨i, h⟩)).symm)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  φ₁ := (relRestrict ⟨_, continuous_quot_mk⟩ (mapsTo_empty (Quot.mk r) A)).φ₁
  comm _ := rfl

theorem bijective_restrict₀ : Function.Bijective hQ.restrict.φ₀ := by
  refine ⟨fun f g h => Subtype.ext (funext fun x => ?_), fun g => ?_⟩
  · obtain ⟨z, rfl⟩ := Quot.exists_rep x
    exact congrFun (congrArg Subtype.val h) z
  · have hg := mem_nodalFunctions.1 g.2
    refine ⟨⟨Quot.lift g.1 fun x y h => ?_, fun x hx => ?_⟩, rfl⟩
    · obtain ⟨i, hi⟩ := (hQ.rel x y).1 h
      have := hg i
      rw [hi] at this
      exact (sub_eq_zero.1 this).symm
    · obtain ⟨i, z, hi, rfl⟩ := (hQ.mem x).1 hx
      have := hg i
      rw [hi] at this
      exact neg_eq_zero.1 this

theorem bijective_restrict₁ [Finite ι] [T2Space N] : Function.Bijective hQ.restrict.φ₁ := by
  let κ := {k : ι × N × N // pt k.1 = some (k.2.1, some k.2.2)}
  have : Finite κ := .of_injective (fun k : κ => k.1.1) fun ⟨⟨i, z, q⟩, h⟩ ⟨⟨j, z', q'⟩, h'⟩ e => by
    obtain rfl : i = j := e
    cases h.symm.trans h'
    rfl
  have hr : r = fun x y => ∃ k : κ, x = k.1.2.1 ∧ y = k.1.2.2 := by
    ext x y
    rw [hQ.rel]
    exact ⟨fun ⟨i, hi⟩ => ⟨⟨(i, x, y), hi⟩, rfl, rfl⟩, fun ⟨⟨k, hk⟩, h, h'⟩ => ⟨k.1, h ▸ h' ▸ hk⟩⟩
  have hA := hQ.finite
  have hp : ∀ k : κ, IsConical k.1.2.1 := fun k => hQ.conical _ _ _ k.2
  have hq : ∀ k : κ, IsConical k.1.2.2 := fun k => hQ.conical_partner _ _ _ k.2
  subst hr
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => eq_zero_of_glued hp hq c fun {x y} s => ?_,
    fun c => ?_⟩
  · exact congrFun (congrFun (congrFun (congrArg Subtype.val hc) x) y) s
  · obtain ⟨e, he⟩ := exists_cocycle_glued hp hq hA c
    exact ⟨e, Subtype.ext (funext fun x => funext fun y => funext fun s => he s)⟩

theorem exists_inverse_restrict [Finite ι] [T2Space N] :
    ∃ χ : Square (nodalCoboundary pt) (relCoboundary A),
      hQ.restrict.comp χ = .id _ ∧ χ.comp hQ.restrict = .id _ :=
  exists_inverse _ hQ.bijective_restrict₀ hQ.bijective_restrict₁

theorem isQuis_restrict [Finite ι] [T2Space N] : hQ.restrict.IsQuis := by
  obtain ⟨χ, h, h'⟩ := hQ.exists_inverse_restrict
  exact isQuis_of_inverse h h'

variable [Fintype ι] [T2Space N] {comp : N → ι} {wind : ι → relCocycles (∅ : Set N)} {p q : ℕ}
  {u : Fin p → ι} {w : Fin q → ι}

theorem exists_orientation (h : IsNodalData comp pt wind) (hO : IsOrder comp pt wind u w) :
    ∃ o : StatementNotions.OpenModuli.Orientation (relCoboundary A),
      o.map hQ.isQuis_restrict = h.orientation hO := by
  obtain ⟨χ, h₁, h₂⟩ := hQ.exists_inverse_restrict
  have hχ := isQuis_of_inverse h₂ h₁
  refine ⟨(h.orientation hO).map hχ, ?_⟩
  rw [Orientation.map_map]
  exact Orientation.map_eq_self _ h₂ _

/-- The orientation of the surface that an order of the items gives. -/
def orientation (h : IsNodalData comp pt wind) (hO : IsOrder comp pt wind u w) :
    StatementNotions.OpenModuli.Orientation (relCoboundary A) :=
  (hQ.exists_orientation h hO).choose

theorem map_orientation (h : IsNodalData comp pt wind) (hO : IsOrder comp pt wind u w) :
    (hQ.orientation h hO).map hQ.isQuis_restrict = h.orientation hO :=
  (hQ.exists_orientation h hO).choose_spec

/-- Renumbering the items multiplies by the signs of the permutations. -/
theorem orientation_perm (h : IsNodalData comp pt wind) {p' q' : ℕ} {u' : Fin p' → ι}
    {w' : Fin q' → ι} (hO : IsOrder comp pt wind u w) (hO' : IsOrder comp pt wind u' w')
    (σ₀ : Fin p' ≃ Fin p) (σ₁ : Fin q' ≃ Fin q) (h₀ : p = p') (h₁ : q = q')
    (hσ₀ : ∀ k, u (σ₀ k) = u' k) (hσ₁ : ∀ k, w (σ₁ k) = w' k) :
    (hQ.orientation h hO).toLine = ((Equiv.Perm.sign (σ₀.trans (finCongr h₀)) *
      Equiv.Perm.sign (σ₁.trans (finCongr h₁)) : ℤˣ) : ℤ) • (hQ.orientation h hO').toLine := by
  rw [← Orientation.detLineMap_map hQ.isQuis_restrict (hQ.orientation h hO), hQ.map_orientation,
    h.orientation_perm hO hO' σ₀ σ₁ h₀ h₁ hσ₀ hσ₁, map_smul, ← hQ.map_orientation h hO',
    Orientation.detLineMap_map]

/-- A map between nodal surfaces that respects the items up to the signs `s`. -/
theorem orientation_map (h : IsNodalData comp pt wind) {N' ι' : Type u} [TopologicalSpace N']
    [T2Space N'] [Fintype ι'] {comp' : N' → ι'} {pt' : ι' → Option (N' × Option N')}
    {wind' : ι' → relCocycles (∅ : Set N')} (h' : IsNodalData comp' pt' wind')
    {r' : N' → N' → Prop} {A' : Set (Quot r')} (hQ' : IsNodalQuotient pt' r' A')
    {f : C(Quot r, Quot r')} {hf : MapsTo f A A'} (hq : (relRestrict f hf).IsQuis) (F : C(N, N'))
    (hF : ∀ n, f (Quot.mk r n) = Quot.mk r' (F n)) (e : ι ≃ ι') (s : ι → ℤˣ)
    (hcomp : ∀ n, comp' (F n) = e (comp n)) (hpt : ∀ i, pt i = none ↔ pt' (e i) = none)
    (hjump : ∀ i f, jump (pt i) (f ∘ F) = s i * jump (pt' (e i)) f)
    (hwind : ∀ i {x y : N} (p : Path x y),
      (wind' (e i)).1 _ _ (p.map F.continuous) = s i * (wind i).1 _ _ p)
    (hO : IsOrder comp pt wind u w) (hO' : IsOrder comp' pt' wind' (e ∘ u) (e ∘ w)) :
    ((hQ'.orientation h' hO').map hq).toLine =
      ((∏ a, s (w a) : ℤˣ) : ℤ) • (hQ.orientation h hO).toLine := by
  let φ : Square (nodalCoboundary pt') (nodalCoboundary pt) :=
    { φ₀ :=
        { toFun := fun g => ⟨g.1 ∘ F, mem_nodalFunctions.2 fun i => by
            rw [hjump, mem_nodalFunctions.1 g.2, mul_zero]⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      φ₁ := (relRestrict F (mapsTo_empty F ∅)).φ₁
      comm := fun _ => rfl }
  have hc : hQ'.restrict.comp φ = (relRestrict f hf).comp hQ.restrict := by
    simp only [Square.comp, Square.mk.injEq]
    refine ⟨LinearMap.ext fun g => Subtype.ext (funext fun n => congrArg g.1 (hF n).symm),
      LinearMap.ext fun c => Subtype.ext (funext fun x => funext fun y => funext fun p => ?_)⟩
    exact VanKampen.congr_of_forall_eq c.1 _ _ fun t => (hF (p t)).symm
  have hφ : φ.IsQuis := by
    obtain ⟨χ, h₁, h₂⟩ := hQ'.exists_inverse_restrict
    have : φ = χ.comp (hQ'.restrict.comp φ) := by
      change φ = (χ.comp hQ'.restrict).comp φ
      rw [h₂]
      rfl
    rw [this, hc]
    exact (isQuis_of_inverse h₂ h₁).comp (hq.comp hQ.isQuis_restrict)
  have key : ((hQ'.orientation h' hO').map hq).map hQ.isQuis_restrict =
      (h'.orientation hO').map hφ := by
    rw [Orientation.map_map, ← hQ'.map_orientation h' hO', Orientation.map_map]
    exact Orientation.map_congr _ _ hc.symm _
  rw [← Orientation.detLineMap_map hQ.isQuis_restrict ((hQ'.orientation h' hO').map hq), key,
    h.orientation_map h' F e s hφ (fun _ => rfl) (fun _ => rfl) hcomp hpt hjump (fun i => ?_) hO hO',
    map_smul, ← hQ.map_orientation h hO, Orientation.detLineMap_map]
  exact Subtype.ext (funext fun x => funext fun y => funext fun p => hwind i p)

end IsNodalQuotient

end Supplements
