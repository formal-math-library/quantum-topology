/-
Cochains evaluated on maps into the induced bar complex.
-/
import Canon.Lemmas.GroupCohomology.TrivialCup
import Canon.Lemmas.StableMappingClass.GroupHomology.InducedBar

/-!
# Pulling cochains back along maps of complexes into the induced bar complex

A cochain of `E` with trivial coefficients is evaluated on the chains of the induced bar complex
by forgetting the group coefficient.  Composed with a map of complexes from the bar complex of
`G` this commutes with the differentials, and homotopic maps give cocycles of one class.
-/

universe u

open CategoryTheory Finsupp Rep groupCohomology

noncomputable section

namespace StableMappingClass

variable {k : Type u} [CommRing k] {E G : Type u} [Group E] [Group G] (p : E →* G)

/-- The evaluation of a function on a chain, the group coefficient counting by its sum. -/
def evalChain {α : Type u} (f : α → k) : (α →₀ MonoidAlgebra k G) →ₗ[k] k :=
  Finsupp.lsum k fun x => f x • ((Finsupp.linearCombination k fun _ : G => (1 : k)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)

/-- The evaluation on a generator times a group element. -/
theorem evalChain_single {α : Type u} (f : α → k) (x : α) (γ : G) (r : k) :
    evalChain f (single x (MonoidAlgebra.single γ r)) = r * f x := by
  simp [evalChain, mul_comm]

/-- The evaluation is blind to translation. -/
theorem evalChain_ρ {α : Type u} (f : α → k) (γ : G) (v : α →₀ MonoidAlgebra k G) :
    evalChain f ((Rep.free k G α).ρ γ v) = evalChain f v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [map_add, hu, hw]
  | single x a =>
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u w hu hw => simp only [single_add, map_add, hu, hw]
    | single γ' r => simp [evalChain_single]

/-- The value of an equivariant map on a generator times a group element. -/
theorem hom_single {α : Type u} {A : Rep k G} (φ : Rep.free k G α ⟶ A) (x : α) (γ : G) (r : k) :
    φ.hom (single x (.single γ r)) = r • A.ρ γ (φ.hom (single x (.single 1 1))) := by
  rw [← Rep.hom_comm_apply, ← map_smul]
  simp

/-- The evaluation after an equivariant map is the evaluation of the pulled back function. -/
theorem evalChain_hom {α β : Type u} (φ : Rep.free k G α ⟶ Rep.free k G β) (f : β → k)
    (v : α →₀ MonoidAlgebra k G) :
    evalChain f (φ.hom v) =
      evalChain (fun x => evalChain f (φ.hom (single x (.single 1 1)))) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [map_add, hu, hw]
  | single x a =>
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u w hu hw => simp only [single_add, map_add, hu, hw]
    | single γ r => rw [hom_single φ x γ r, map_smul, evalChain_ρ, evalChain_single, smul_eq_mul]

/-- The evaluation takes the pushed forward differential to the differential of cochains. -/
theorem evalChain_inducedBarD {n : ℕ} (f : (Fin n → E) → k)
    (v : (Fin (n + 1) → E) →₀ MonoidAlgebra k G) :
    evalChain f ((inducedBarD k p n).hom v) =
      evalChain (inhomogeneousCochains.d (Rep.trivial k E k) n f) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [map_add, hu, hw]
  | single x a =>
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u w hu hw => simp only [single_add, map_add, hu, hw]
    | single γ r =>
      rw [inducedBarD_single, map_add, map_sum, evalChain_single, evalChain_single,
        inhomogeneousCochains.d_hom_apply]
      simp only [evalChain_single]
      change _ = r * (f (fun i => x i.succ) + ∑ j : Fin (n + 1),
        (-1 : k) ^ ((j : ℕ) + 1) • f (j.contractNth (· * ·) x))
      rw [mul_add, Finset.mul_sum]
      simp only [smul_eq_mul, mul_assoc]

/-- The zero function evaluates to zero. -/
theorem evalChain_zero {α : Type u} (v : α →₀ MonoidAlgebra k G) :
    evalChain (0 : α → k) v = 0 := by
  have h : evalChain (k := k) (G := G) (0 : α → k) = 0 :=
    Finsupp.lhom_ext' fun x => MonoidAlgebra.lhom_ext' fun γ => LinearMap.ext_ring <| by
      simp [evalChain_single]
  rw [h, LinearMap.zero_apply]

/-- The bar differential is the differential induced along the identity. -/
theorem inducedBarD_id (n : ℕ) : inducedBarD k (MonoidHom.id G) n = barComplex.d k G n :=
  rfl

/-- The pull-back of a cochain along an equivariant map. -/
def pullCochain {α β : Type u} (φ : Rep.free k G α ⟶ Rep.free k G β) (f : β → k) : α → k :=
  fun x => evalChain f (φ.hom (single x (.single 1 1)))

/-- The pull-back along a map of complexes commutes with the differentials. -/
theorem d_pullCochain {n m : ℕ} {φ : Rep.free k G (Fin n → G) ⟶ Rep.free k G (Fin m → E)}
    {φ' : Rep.free k G (Fin (n + 1) → G) ⟶ Rep.free k G (Fin (m + 1) → E)}
    (h : φ' ≫ inducedBarD k p m = barComplex.d k G n ≫ φ) (f : (Fin m → E) → k) :
    inhomogeneousCochains.d (Rep.trivial k G k) n (pullCochain φ f) =
      pullCochain φ' (inhomogeneousCochains.d (Rep.trivial k E k) m f) := by
  funext g
  have h1 : (inducedBarD k p m).hom (φ'.hom (single g (.single 1 1))) =
      φ.hom ((barComplex.d k G n).hom (single g (.single 1 1))) :=
    congrArg (fun ψ : Rep.free k G (Fin (n + 1) → G) ⟶ Rep.free k G (Fin m → E) =>
      ψ.hom (single g (.single 1 1))) h
  have h2 := congrArg (evalChain f) h1
  rw [evalChain_inducedBarD, evalChain_hom φ, ← inducedBarD_id,
    evalChain_inducedBarD (MonoidHom.id G), evalChain_single, one_mul] at h2
  exact h2.symm

/-- A cochain that a map of complexes pulls back is closed if the cochain is. -/
theorem d_pullCochain_eq_zero {n m : ℕ}
    {φ : Rep.free k G (Fin n → G) ⟶ Rep.free k G (Fin m → E)}
    {φ' : Rep.free k G (Fin (n + 1) → G) ⟶ Rep.free k G (Fin (m + 1) → E)}
    (h : φ' ≫ inducedBarD k p m = barComplex.d k G n ≫ φ)
    (z : cocycles (Rep.trivial k E k) m) :
    inhomogeneousCochains.d (Rep.trivial k G k) n
      (pullCochain φ (iCocycles (Rep.trivial k E k) m z)) = 0 := by
  rw [d_pullCochain p h, TrivialCup.d_iCocycles]
  funext g
  exact evalChain_zero _

/-- Maps that differ by a boundary pull a cocycle back to one cochain. -/
theorem pullCochain_eq_of_homotopy {α : Type u} {m : ℕ}
    {φ φ' : Rep.free k G α ⟶ Rep.free k G (Fin m → E)}
    {h : Rep.free k G α ⟶ Rep.free k G (Fin (m + 1) → E)}
    (hh : φ - φ' = h ≫ inducedBarD k p m) (z : cocycles (Rep.trivial k E k) m) :
    pullCochain φ (iCocycles (Rep.trivial k E k) m z) =
      pullCochain φ' (iCocycles (Rep.trivial k E k) m z) := by
  funext g
  have h1 : φ.hom (single g (.single 1 1)) - φ'.hom (single g (.single 1 1)) =
      (inducedBarD k p m).hom (h.hom (single g (.single 1 1))) :=
    congrArg (fun ψ : Rep.free k G α ⟶ Rep.free k G (Fin m → E) =>
      ψ.hom (single g (.single 1 1))) hh
  have h2 := congrArg (evalChain (iCocycles (Rep.trivial k E k) m z)) h1
  rw [map_sub, evalChain_inducedBarD, TrivialCup.d_iCocycles] at h2
  refine sub_eq_zero.1 (h2.trans ?_)
  exact evalChain_zero _

/-- In positive degree homotopic maps pull a cocycle back to cochains differing by a coboundary. -/
theorem pullCochain_sub_eq_d_of_homotopy {n m : ℕ}
    {φ φ' : Rep.free k G (Fin (n + 1) → G) ⟶ Rep.free k G (Fin m → E)}
    {h' : Rep.free k G (Fin (n + 1) → G) ⟶ Rep.free k G (Fin (m + 1) → E)}
    {h : Rep.free k G (Fin n → G) ⟶ Rep.free k G (Fin m → E)}
    (hh : φ - φ' = h' ≫ inducedBarD k p m + barComplex.d k G n ≫ h)
    (z : cocycles (Rep.trivial k E k) m) :
    pullCochain φ (iCocycles (Rep.trivial k E k) m z) -
        pullCochain φ' (iCocycles (Rep.trivial k E k) m z) =
      inhomogeneousCochains.d (Rep.trivial k G k) n
        (pullCochain h (iCocycles (Rep.trivial k E k) m z)) := by
  funext g
  have h1 : φ.hom (single g (.single 1 1)) - φ'.hom (single g (.single 1 1)) =
      (inducedBarD k p m).hom (h'.hom (single g (.single 1 1))) +
        h.hom ((barComplex.d k G n).hom (single g (.single 1 1))) :=
    congrArg (fun ψ : Rep.free k G (Fin (n + 1) → G) ⟶ Rep.free k G (Fin m → E) =>
      ψ.hom (single g (.single 1 1))) hh
  have h2 := congrArg (evalChain (iCocycles (Rep.trivial k E k) m z)) h1
  rw [map_sub, map_add, evalChain_inducedBarD, TrivialCup.d_iCocycles, evalChain_hom h,
    ← inducedBarD_id, evalChain_inducedBarD (MonoidHom.id G), evalChain_single, one_mul] at h2
  refine h2.trans ?_
  exact (congrArg (· + _) (evalChain_zero _)).trans (zero_add _)

/-- Cocycles that differ by a coboundary have the same class. -/
theorem π_eq_of_sub_eq_d {n : ℕ} {w w' : cocycles (Rep.trivial k G k) (n + 1)}
    (h : (Fin n → G) → k)
    (hw : iCocycles (Rep.trivial k G k) (n + 1) w - iCocycles (Rep.trivial k G k) (n + 1) w' =
      inhomogeneousCochains.d (Rep.trivial k G k) n h) :
    π (Rep.trivial k G k) (n + 1) w = π (Rep.trivial k G k) (n + 1) w' := by
  rw [← sub_eq_zero, ← map_sub, TrivialCup.π_eq_zero_iff, CochainComplex.prev_nat_succ]
  refine ⟨h, ?_⟩
  apply (ModuleCat.mono_iff_injective (iCocycles _ (n + 1))).1 inferInstance
  refine (ConcreteCategory.congr_hom ((inhomogeneousCochains
    (Rep.trivial k G k)).toCycles_i n (n + 1)) h).trans ?_
  rw [inhomogeneousCochains.d_def, map_sub]
  exact hw.symm

/-- **Homotopic transfers give one class**: cocycles with the values of the pull-backs of a
cocycle along two homotopic maps two degrees up have equal classes. -/
theorem π_eq_of_pullCochain {n : ℕ}
    {f f' : ∀ i, Rep.free k G (Fin i → G) ⟶ Rep.free k G (Fin (i + 2) → E)}
    (h : ∀ i, Rep.free k G (Fin i → G) ⟶ Rep.free k G (Fin (i + 3) → E))
    (h₀ : f 0 - f' 0 = h 0 ≫ inducedBarD k p 2)
    (hs : ∀ i, f (i + 1) - f' (i + 1) =
      h (i + 1) ≫ inducedBarD k p (i + 3) + barComplex.d k G i ≫ h i)
    (z : cocycles (Rep.trivial k E k) (n + 2)) (w w' : cocycles (Rep.trivial k G k) n)
    (hw : iCocycles (Rep.trivial k G k) n w =
      pullCochain (f n) (iCocycles (Rep.trivial k E k) (n + 2) z))
    (hw' : iCocycles (Rep.trivial k G k) n w' =
      pullCochain (f' n) (iCocycles (Rep.trivial k E k) (n + 2) z)) :
    π (Rep.trivial k G k) n w = π (Rep.trivial k G k) n w' := by
  cases n with
  | zero =>
    congr 1
    apply (ModuleCat.mono_iff_injective (iCocycles _ 0)).1 inferInstance
    exact hw.trans ((pullCochain_eq_of_homotopy p h₀ z).trans hw'.symm)
  | succ i =>
    refine π_eq_of_sub_eq_d (pullCochain (h i) (iCocycles (Rep.trivial k E k) (i + 3) z)) ?_
    rw [hw, hw']
    exact pullCochain_sub_eq_d_of_homotopy p (hs i) z

/-- Every pull-back of a cocycle along a map of complexes is the cochain of a cocycle. -/
theorem exists_cocycle_pullCochain {n m : ℕ}
    {φ : Rep.free k G (Fin n → G) ⟶ Rep.free k G (Fin m → E)}
    {φ' : Rep.free k G (Fin (n + 1) → G) ⟶ Rep.free k G (Fin (m + 1) → E)}
    (h : φ' ≫ inducedBarD k p m = barComplex.d k G n ≫ φ)
    (z : cocycles (Rep.trivial k E k) m) :
    ∃ w : cocycles (Rep.trivial k G k) n, iCocycles (Rep.trivial k G k) n w =
      pullCochain φ (iCocycles (Rep.trivial k E k) m z) :=
  ⟨cocyclesMk (A := Rep.trivial k G k) _ (d_pullCochain_eq_zero p h z),
    iCocycles_mk _ (d_pullCochain_eq_zero p h z)⟩

end StableMappingClass
