/-
The integral of a product with a class that dies on the surface with boundary.
-/
import Canon.Lemmas.StableMappingClass.Kappa.BoundaryTransfer
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# The product rule

Let `z` be a two-cocycle of `E` that is a coboundary on `U`, with value `a` on the fibre.  The
integral of `z ∪ w` along the fibre is `a` times the restriction of `w` to the section: the
difference of `w` and the class pulled back from the section vanishes on the section, so its
product with `z` integrates to zero, and the projection formula does the rest.

## Main results

* `StableMappingClass.BoundaryChains.pullCochain_transfer_two`: the value of `z` on the fibre.
* `StableMappingClass.BoundaryChains.π_mul_eq_smul`: the product rule.
-/

universe u

open CategoryTheory Finsupp Rep groupCohomology

noncomputable section

namespace StableMappingClass

variable {k : Type u} [CommRing k] {E U C G : Type u} [Group E] [Group U] [Group C] [Group G]

/-- The pull-back of a cocycle is a cocycle. -/
theorem d_comp_iCocycles {H K : Type u} [Group H] [Group K] (f : H →* K) {n : ℕ}
    (z : cocycles (Rep.trivial k K k) n) :
    inhomogeneousCochains.d (Rep.trivial k H k) n
      (fun x => iCocycles (Rep.trivial k K k) n z (f ∘ x)) = 0 := by
  rw [d_comp_hom f, TrivialCup.d_iCocycles]
  rfl

/-- The pull-back of a cocycle along a homomorphism. -/
def pullCocycle {H K : Type u} [Group H] [Group K] (f : H →* K) {n : ℕ}
    (z : cocycles (Rep.trivial k K k) n) : cocycles (Rep.trivial k H k) n :=
  cocyclesMk (A := Rep.trivial k H k) (fun x => iCocycles (Rep.trivial k K k) n z (f ∘ x))
    (d_comp_iCocycles f z)

/-- The values of the pull-back of a cocycle. -/
theorem iCocycles_pullCocycle {H K : Type u} [Group H] [Group K] (f : H →* K) {n : ℕ}
    (z : cocycles (Rep.trivial k K k) n) :
    iCocycles (Rep.trivial k H k) n (pullCocycle f z) =
      fun x => iCocycles (Rep.trivial k K k) n z (f ∘ x) :=
  iCocycles_mk _ (d_comp_iCocycles f z)

/-- Pulling a function back along a map is additive in the function. -/
theorem pullCochain_fun_add {α β : Type u} (φ : Rep.free k G α ⟶ Rep.free k G β)
    (f f' : β → k) : pullCochain φ (f + f') = pullCochain φ f + pullCochain φ f' :=
  funext fun _ => evalChain_fun_add f f' _

/-- Composition of a product of cochains with a homomorphism. -/
theorem mulAt_comp {H K : Type u} [Group H] [Group K] (f : H →* K) {p q n : ℕ} (h : p + q = n)
    (a : (Fin p → K) → k) (b : (Fin q → K) → k) (x : Fin n → H) :
    TrivialCup.mulAt h a b (f ∘ x) =
      TrivialCup.mulAt h (fun y => a (f ∘ y)) (fun y => b (f ∘ y)) x :=
  rfl

namespace BoundaryChains

variable {pE : E →* G} {pU : U →* G} {pC : C →* G} {r : U →* E} {j : C →* U} {s : G →* E}
  (B : BoundaryChains k pU pC j)

/-- The value on the fibre of a two-cochain that vanishes on the section and is a coboundary on
`U`: the value of its primitive at the loop. -/
theorem pullCochain_transfer_two {c : C}
    (hB : ∀ x, (B.loop 0).hom (gen k x) = single ![c] (.single 1 1))
    (f : (Fin 2 → E) → k) (hf : ∀ x : Fin 2 → G, f (s ∘ x) = 0) (h : (Fin 1 → U) → k)
    (hh : inhomogeneousCochains.d (Rep.trivial k U k) 1 h = fun x => f (r ∘ x)) (x : Fin 0 → G) :
    pullCochain (B.transfer r s 0) f x = h ![j c] := by
  rw [B.pullCochain_transfer f hf, ← hh, B.pullCochain_fill_zero, pow_zero, one_smul]
  change evalChain _ ((B.loop 0).hom (gen k x)) = _
  rw [hB, evalChain_single, one_mul]
  congr 1
  funext i
  fin_cases i
  rfl

/-- **The product rule.** -/
theorem π_mul_eq_smul (hr : pE.comp r = pU) (hs : pE.comp s = MonoidHom.id G)
    (hrj : r.comp j = s.comp pC)
    (z : cocycles (Rep.trivial k E k) 2) (a : k)
    (ha : ∀ x, pullCochain (B.transfer r s 0) (iCocycles (Rep.trivial k E k) 2 z) x = a)
    (h : (Fin 1 → U) → k)
    (hh : inhomogeneousCochains.d (Rep.trivial k U k) 1 h =
      fun x => iCocycles (Rep.trivial k E k) 2 z (r ∘ x))
    {m n : ℕ} (hm : 2 + n = m + 2) (hnm : n = m) (w : cocycles (Rep.trivial k E k) n)
    (v : cocycles (Rep.trivial k G k) m)
    (hv : ∀ x, iCocycles (Rep.trivial k G k) m v x =
      iCocycles (Rep.trivial k E k) n w (fun i => s (x (Fin.cast hnm i))))
    (u : cocycles (Rep.trivial k G k) m)
    (hu : iCocycles (Rep.trivial k G k) m u = pullCochain (B.transfer r s m)
      (TrivialCup.mulAt hm (iCocycles (Rep.trivial k E k) 2 z)
        (iCocycles (Rep.trivial k E k) n w))) :
    π (Rep.trivial k G k) m u = a • π (Rep.trivial k G k) m v := by
  subst hnm
  have hsE : ∀ g, pE (s g) = g := fun g => DFunLike.congr_fun hs g
  set zf := iCocycles (Rep.trivial k E k) 2 z with hzf
  set w₀ := iCocycles (Rep.trivial k E k) n (w - pullCocycle pE v) with hw₀
  have hsplit : iCocycles (Rep.trivial k E k) n w =
      w₀ + iCocycles (Rep.trivial k E k) n (pullCocycle pE v) := by
    rw [hw₀, map_sub, sub_add_cancel]
  have hw₀s : ∀ x : Fin n → G, w₀ (s ∘ x) = 0 := fun x => by
    rw [hw₀, map_sub]
    change iCocycles (Rep.trivial k E k) n w (s ∘ x) -
      iCocycles (Rep.trivial k E k) n (pullCocycle pE v) (s ∘ x) = 0
    rw [iCocycles_pullCocycle, sub_eq_zero]
    change _ = iCocycles (Rep.trivial k G k) n v (pE ∘ s ∘ x)
    rw [show pE ∘ s ∘ x = x from funext fun i => hsE (x i), hv]
    rfl
  have hd : ∀ {a : cocycles (Rep.trivial k E k) n},
      inhomogeneousCochains.d (Rep.trivial k E k) (n + 2)
        (TrivialCup.mulAt hm zf (iCocycles (Rep.trivial k E k) n a)) = 0 := fun {a} => by
    refine (TrivialCup.d_mulAt hm _ _).trans ?_
    rw [hzf, TrivialCup.d_iCocycles, TrivialCup.d_iCocycles]
    funext x
    change (0 : k) * _ + ((-1 : ℤ) ^ 2) • (_ * (0 : k)) = 0
    simp
  obtain ⟨u₀, hu₀⟩ := exists_cocycle_pullCochain pE (B.transfer_comm hr hs hrj n)
    (cocyclesMk (A := Rep.trivial k E k) (TrivialCup.mulAt hm zf w₀) hd)
  obtain ⟨u₁, hu₁⟩ := exists_cocycle_pullCochain pE (B.transfer_comm hr hs hrj n)
    (cocyclesMk (A := Rep.trivial k E k)
      (TrivialCup.mulAt hm zf (iCocycles (Rep.trivial k E k) n (pullCocycle pE v))) hd)
  rw [iCocycles_mk] at hu₀ hu₁
  have hu' : u = u₀ + u₁ := by
    apply (ModuleCat.mono_iff_injective (iCocycles _ n)).1 inferInstance
    rw [map_add, hu₀, hu₁, hu, ← pullCochain_fun_add]
    congr 1
    funext x
    rw [hsplit]
    exact mul_add _ _ _
  have h₀ : π (Rep.trivial k G k) n u₀ = 0 := by
    refine B.π_eq_zero (TrivialCup.mulAt hm zf w₀)
      (fun x => by
        rw [mulAt_comp]
        simp [TrivialCup.mulAt, hw₀s])
      (TrivialCup.mulAt (p := 1) (q := n) (n := n + 1) (by omega) h fun y => w₀ (r ∘ y)) ?_ ?_
      u₀ hu₀
    · refine (TrivialCup.d_mulAt _ _ _).trans ?_
      have hd₀ : inhomogeneousCochains.d (Rep.trivial k U k) n (fun y => w₀ (r ∘ y)) = 0 := by
        rw [d_comp_hom]
        funext y
        rw [hw₀, TrivialCup.d_iCocycles]
        rfl
      rw [hd₀, hh]
      funext x
      change _ * _ + ((-1 : ℤ) ^ 1) • (_ * (0 : k)) = _
      simp [TrivialCup.mulAt, Function.comp_def]
    · intro x
      have hx : ∀ y : Fin n → C, w₀ (r ∘ j ∘ y) = 0 := fun y => by
        have e : r ∘ j ∘ y = s ∘ (pC ∘ y) := funext fun i => DFunLike.congr_fun hrj (y i)
        rw [e]
        exact hw₀s _
      rw [mulAt_comp]
      simp only [TrivialCup.mulAt]
      exact mul_eq_zero_of_right _ (hx _)
  have h₁ : π (Rep.trivial k G k) n u₁ = a • π (Rep.trivial k G k) n v := by
    refine π_pullCochain_cap pE (B.transfer_comm hr hs hrj) z a ha v u₁ ?_
    rw [hu₁]
    congr 1
    funext x
    rw [iCocycles_pullCocycle]
    simp only [TrivialCup.mulAt, hzf, Function.comp_def]
    refine congrArg₂ (· * ·) (congrArg zf (funext fun i => ?_))
      (congrArg (iCocycles (Rep.trivial k G k) n v) (funext fun i => congrArg pE
        (congrArg x (Fin.ext ?_))))
    · fin_cases i <;> rfl
    · simp
      omega
  rw [hu', map_add, h₀, h₁, zero_add]

end BoundaryChains

end StableMappingClass
