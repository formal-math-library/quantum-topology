/-
The standard symplectic lattice has no further cycles.
-/
import Canon.Lemmas.GroupTheory.JohnsonTrilinear
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.Covering

/-!
# The standard symplectic lattice

The form on the exponents of the generators `a i`, `b i` is a lattice in the sense of this
directory; for one handle it is a plane and for more it contains two orthogonal planes, so its
transports have potentials and its coverings are injective in every positive genus.  Any two
primitive vectors are joined by adjacent ones.

## Main results

* `StableMappingClass.Unimodular.isLattice_form`
* `StableMappingClass.Unimodular.hasPotentials_form`
* `StableMappingClass.Unimodular.reachable_form`
-/

open Surface.Johnson

namespace StableMappingClass.Unimodular

universe u

variable {g : ℕ}

/-- The product with the basis vector of a left generator reads off the right coordinate. -/
theorem form_single_inl (v : Homology g) (i : Fin g) :
    form v (Finsupp.single (Sum.inl i) 1) = v (Sum.inr i) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => simp [hf, hf']
  | single p k =>
    rw [← Finsupp.smul_single_one, map_zsmul, LinearMap.smul_apply, form_single]
    rcases p with j | j <;> simp [Matrix.J, Matrix.one_apply, Finsupp.single_apply]

/-- The product with the basis vector of a right generator reads off the left coordinate. -/
theorem form_single_inr (v : Homology g) (i : Fin g) :
    form v (Finsupp.single (Sum.inr i) 1) = -v (Sum.inl i) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => simp [hf, hf']; ring
  | single p k =>
    rw [← Finsupp.smul_single_one, map_zsmul, LinearMap.smul_apply, form_single]
    rcases p with j | j <;> simp [Matrix.J, Matrix.one_apply, Finsupp.single_apply]

/-- The standard form is alternating. -/
theorem form_self (v : Homology g) : form v v = 0 := by
  classical
  have hswap : (form (g := g)).flip = -form :=
    Finsupp.lhom_ext' fun p => LinearMap.ext_ring <| Finsupp.lhom_ext' fun q =>
      LinearMap.ext_ring <| by
        show form (Finsupp.single q 1) (Finsupp.single p 1) =
          -form (Finsupp.single p 1) (Finsupp.single q 1)
        rw [form_single, form_single]
        have := congrFun (congrFun (Matrix.J_transpose (Fin g) ℤ) p) q
        simpa using this
  have h2 := LinearMap.congr_fun (LinearMap.congr_fun hswap v) v
  simp only [LinearMap.flip_apply, LinearMap.neg_apply] at h2
  omega

/-- The standard form is a lattice. -/
theorem isLattice_form (g : ℕ) : IsLattice (form (g := g)) := by
  classical
  refine ⟨form_self, fun r hr => ?_⟩
  obtain ⟨d₀, hd₀⟩ := (IsPrincipalIdealRing.principal (R := ℤ) (LinearMap.range (form r))).1
  have hdvd : ∀ p, d₀ ∣ r p := fun p => by
    have hmem : ∀ v, d₀ ∣ form r v := fun v => by
      have := LinearMap.mem_range_self (form r) v
      rw [hd₀, Submodule.mem_span_singleton] at this
      obtain ⟨k, hk⟩ := this
      exact ⟨k, by rw [← hk, smul_eq_mul, mul_comm]⟩
    rcases p with i | i
    · exact dvd_neg.1 (form_single_inr r i ▸ hmem _)
    · exact form_single_inl r i ▸ hmem _
  have hd0 : d₀ ≠ 0 := fun h0 => hr (Finsupp.ext fun p => by simpa [h0] using hdvd p)
  obtain ⟨w, hw⟩ : ∃ w, form r w = d₀ := by
    have : d₀ ∈ LinearMap.range (form r) := by rw [hd₀]; exact Submodule.mem_span_singleton_self _
    exact this
  set u : Homology g := r.mapRange (fun k => k / d₀) (by simp) with hu
  have hru : r = d₀ • u := Finsupp.ext fun p => by
    simp [hu, Int.mul_ediv_cancel' (hdvd p)]
  have huw : form u w = 1 := by
    rw [hru, map_zsmul, LinearMap.smul_apply, smul_eq_mul] at hw
    exact mul_left_cancel₀ hd0 (hw.trans (mul_one d₀).symm)
  rcases lt_or_gt_of_ne hd0 with hneg | hpos
  · exact ⟨-d₀, -u, by omega, by rw [hru]; simp, IsPrimitive.neg ⟨w, huw⟩⟩
  · exact ⟨d₀, u, hpos, hru, w, huw⟩

/-- Two handles give two orthogonal planes. -/
theorem isPlanePair_form {i j : Fin g} (hij : i ≠ j) :
    IsPlanePair (form (g := g)) (Finsupp.single (Sum.inr i) 1) (Finsupp.single (Sum.inl i) 1)
      (Finsupp.single (Sum.inr j) 1) (Finsupp.single (Sum.inl j) 1) := by
  constructor <;> simp [form_single, Matrix.J, hij]

/-- One handle gives a plane. -/
theorem isPlane_form :
    IsPlane (form (g := 1)) (Finsupp.single (Sum.inr 0) 1) (Finsupp.single (Sum.inl 0) 1) := by
  refine ⟨by simp [form_single, Matrix.J], fun v => ?_⟩
  rw [(isLattice_form 1).swap v (Finsupp.single (Sum.inr (0 : Fin 1)) 1), form_single_inl,
    form_single_inr]
  ext p
  rcases p with k | k <;> fin_cases k <;> simp

/-- The standard lattice of positive genus has potentials. -/
theorem hasPotentials_form (hg : 1 ≤ g) : HasPotentials.{u} (form (g := g)) := by
  obtain rfl | h2 : g = 1 ∨ 2 ≤ g := by omega
  · exact hasPotentials_of_plane (isLattice_form 1) isPlane_form
  · exact hasPotentials_of_planePair (isLattice_form g)
      (isPlanePair_form (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp [Fin.ext_iff]))

/-- Any two primitive vectors are joined by adjacent vectors. -/
theorem reachable_form (hg : 1 ≤ g) {x y : Homology g} (hx : IsPrimitive form x)
    (hy : IsPrimitive form y) : Relation.ReflTransGen (Adj form) x y := by
  have h := isLattice_form g
  obtain rfl | h2 : g = 1 ∨ 2 ≤ g := by omega
  · have hpl := isPlane_form
    set a : Homology 1 := Finsupp.single (Sum.inr 0) 1
    set b : Homology 1 := Finsupp.single (Sum.inl 0) 1
    have descend : ∀ n x, IsPrimitive form x → (form a x).natAbs = n →
        Relation.ReflTransGen (Adj form) x a ∧ Relation.ReflTransGen (Adj form) a x := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro x hx hn
        by_cases h1 : 1 < n
        · obtain ⟨c, hc, hlt⟩ := IsPlane.exists_lower (a := a) h hx (hn ▸ h1)
          obtain ⟨h₁, h₂⟩ := ih _ (hn ▸ hlt) c hc.isPrimitive rfl
          exact ⟨h₁.head (h.adj_symm hc), h₂.tail hc⟩
        · by_cases h0 : n = 1
          · have := adj_iff_natAbs.2 (hn.trans h0)
            exact ⟨.single (h.adj_symm this), .single this⟩
          · rcases hpl.eq_of_height_zero h hx (by omega) with rfl | rfl
            · exact ⟨.refl, .refl⟩
            · have h₁ : Adj form a b := Or.inl hpl.pairing
              have h₂ : Adj form b (-a) := (h.adj_symm h₁).neg_right
              exact ⟨(Relation.ReflTransGen.single (h.adj_symm h₂)).tail (h.adj_symm h₁),
                (Relation.ReflTransGen.single h₁).tail h₂⟩
    exact (descend _ x hx rfl).1.trans (descend _ y hy rfl).2
  · have hpl := isPlanePair_form (g := g) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
      (by simp [Fin.ext_iff])
    have to_e : ∀ x, IsPrimitive form x →
        Relation.ReflTransGen (Adj form) x (Finsupp.single (Sum.inr (⟨0, by omega⟩ : Fin g)) 1) ∧
        Relation.ReflTransGen (Adj form) (Finsupp.single (Sum.inr (⟨0, by omega⟩ : Fin g)) 1)
          x := by
      intro x hx
      obtain ⟨w, hw⟩ := hx
      obtain ⟨z, u, hxz, -, hz, -⟩ := exists_middle h hpl (x := x) (Or.inl hw) ⟨_, hpl.first⟩
      obtain ⟨c, hec, hzc⟩ := hz.exists_common
      exact ⟨((Relation.ReflTransGen.single hxz).tail hzc).tail (h.adj_symm hec),
        ((Relation.ReflTransGen.single hec).tail (h.adj_symm hzc)).tail (h.adj_symm hxz)⟩
    exact (to_e x hx).1.trans (to_e y hy).2

/-- **Coverings of the standard unimodular graph are injective.** -/
theorem injective_of_covering_form (hg : 1 ≤ g) {X : Type u} (p : X → Homology g)
    (R : X → X → Prop) (symm : ∀ x y, R x y → R y x)
    (edge : ∀ x y, R x y → Adj form (p x) (p y))
    (lift : ∀ x w, Adj form (p x) w → ∃! y, R x y ∧ p y = w)
    (close : ∀ x y z, R x y → R y z → IsSmallTriangle form (p x) (p y) (p z) → R x z)
    (connected : ∀ x y, Relation.ReflTransGen R x y) : Function.Injective p :=
  (hasPotentials_form hg).injective_of_covering (isLattice_form g) p R symm edge lift close
    connected

end StableMappingClass.Unimodular
