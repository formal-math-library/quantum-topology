import Canon.GroupCohomology.TrivialCup
import Canon.Lemmas.StableMappingClass.Classifying.Cohomology
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# The simplicial classifying space of a discrete group and group cohomology

The `n`-simplices of `StableMappingClass.Classifying.barSSet G` are the labellings of the pairs
of vertices of the `n`-simplex by elements of `G` that multiply along triangles; they are the
`n`-tuples of the labels of the edges from each vertex to the next.  Its cochains are the
inhomogeneous cochains of `G`, so its cohomology is that of `G`.

## Main results

* `StableMappingClass.Classifying.bijective_barClass`: `H^n(G, k) → H^n(BG; k)` is an isomorphism.
-/

universe u

open CategoryTheory Simplicial Opposite AlgebraicTopology
open groupCohomology.TrivialCup (face face_apply d_trivial_apply mulAt)

noncomputable section

namespace StableMappingClass.Classifying

variable (G : Type u) [Group G]

/-- The labellings of the pairs of `n + 1` vertices that multiply along triangles. -/
def BarSimplex (n : ℕ) : Type u :=
  {g : Fin (n + 1) → Fin (n + 1) → G // ∀ i j l, g i j * g j l = g i l}

variable {G}

/-- The labelling pulled back along a map of vertices. -/
def BarSimplex.pullback {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (g : BarSimplex G n) :
    BarSimplex G m :=
  ⟨fun i j => g.1 (f i) (f j), fun _ _ _ => g.2 _ _ _⟩

/-- A label of a pair of equal vertices is one. -/
theorem BarSimplex.self {n : ℕ} (g : BarSimplex G n) (i : Fin (n + 1)) : g.1 i i = 1 :=
  mul_eq_right.1 (g.2 i i i)

variable (G) in
/-- The simplicial classifying space `BG` of a discrete group. -/
def barSSet : SSet.{u} where
  obj l := BarSimplex G l.unop.len
  map α := ↾fun g => BarSimplex.pullback α.unop.toOrderHom g
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Labels of pairs of vertices with the same numbers are equal. -/
theorem label_congr {n : ℕ} (g : BarSimplex G n) {i j i' j' : Fin (n + 1)}
    (hi : (i : ℕ) = i') (hj : (j : ℕ) = j') : g.1 i j = g.1 i' j' := by
  rw [Fin.ext hi, Fin.ext hj]

/-- The labels of the edges from each vertex to the next. -/
def edges {n : ℕ} (g : (barSSet G) _⦋n⦌) : Fin n → G := fun i => g.1 i.castSucc i.succ

/-- The labels from the first vertex are the partial products of the edges. -/
theorem partialProd_edges {n : ℕ} (g : (barSSet G) _⦋n⦌) (l : Fin (n + 1)) :
    Fin.partialProd (edges g) l = g.1 0 l := by
  induction l using Fin.induction with
  | zero => rw [Fin.partialProd_zero]; exact (BarSimplex.self g 0).symm
  | succ i ih => rw [Fin.partialProd_succ, ih]; exact g.2 _ _ _

/-- The simplex with given labels from each vertex to the next. -/
def ofEdges {n : ℕ} (x : Fin n → G) : (barSSet G) _⦋n⦌ :=
  ⟨fun i j => (Fin.partialProd x i)⁻¹ * Fin.partialProd x j, fun _ _ _ => by group⟩

/-- Simplices are tuples of edge labels. -/
def edgesEquiv (n : ℕ) : (barSSet G) _⦋n⦌ ≃ (Fin n → G) where
  toFun := edges
  invFun := ofEdges
  left_inv g := by
    refine Subtype.ext (funext fun i => funext fun j => ?_)
    show (Fin.partialProd (edges g) i)⁻¹ * Fin.partialProd (edges g) j = g.1 i j
    rw [partialProd_edges, partialProd_edges, inv_mul_eq_iff_eq_mul]
    exact (g.2 0 i j).symm
  right_inv x := funext fun i => Fin.partialProd_right_inv x i

/-- The edges of a face. -/
theorem edges_δ {n : ℕ} (i : Fin (n + 2)) (g : (barSSet G) _⦋n + 1⦌) :
    edges ((barSSet G).δ i g) = face i (edges g) := by
  funext r
  have hr := r.isLt
  rw [face_apply]
  show g.1 ((SimplexCategory.δ i).toOrderHom r.castSucc) ((SimplexCategory.δ i).toOrderHom r.succ)
    = _
  by_cases h₁ : (r : ℕ) + 1 < i
  · rw [if_pos h₁]
    show _ = g.1 r.castSucc.castSucc r.castSucc.succ
    exact label_congr g (simplexδ_val_of_lt i r.castSucc (by simp; omega))
      (simplexδ_val_of_lt i r.succ (by simp; omega))
  · rw [if_neg h₁]
    by_cases h₂ : (r : ℕ) + 1 = i
    · rw [if_pos h₂]
      show _ = g.1 r.castSucc.castSucc r.castSucc.succ * g.1 r.succ.castSucc r.succ.succ
      rw [show r.succ.castSucc = r.castSucc.succ from Fin.ext rfl, g.2]
      exact label_congr g (simplexδ_val_of_lt i r.castSucc (by simp; omega))
        (simplexδ_val_of_le i r.succ (by simp; omega))
    · rw [if_neg h₂]
      show _ = g.1 r.succ.castSucc r.succ.succ
      exact label_congr g (simplexδ_val_of_le i r.castSucc (by simp; omega))
        (simplexδ_val_of_le i r.succ (by simp; omega))

variable {H : Type u} [Group H]

/-- The map of classifying spaces of a homomorphism of groups. -/
def barMap (φ : G →* H) : barSSet G ⟶ barSSet H where
  app l := ↾fun g => ⟨fun i j => φ (g.1 i j), fun i j m => by rw [← map_mul, g.2]⟩
  naturality _ _ _ := rfl

/-- The edges of the image of a simplex under the map of a homomorphism. -/
theorem edges_barMap (φ : G →* H) {n : ℕ} (g : (barSSet G) _⦋n⦌) :
    edges ((barMap φ).app _ g) = φ ∘ edges g :=
  rfl

variable {k : Type u} [CommRing k]

variable (k) in
/-- Inhomogeneous cochains as cochains of the classifying space. -/
def barCochain (n : ℕ) : ((Fin n → G) → k) ≃ₗ[k] ((barSSet G) _⦋n⦌ → k) :=
  LinearEquiv.funCongrLeft k k (edgesEquiv n)

/-- The value of a cochain of the classifying space. -/
theorem barCochain_apply {n : ℕ} (f : (Fin n → G) → k) (g : (barSSet G) _⦋n⦌) :
    barCochain k n f g = f (edges g) :=
  rfl

/-- The identification of cochains commutes with the differentials. -/
theorem dCochain_barCochain {n : ℕ} (f : (Fin n → G) → k) :
    dCochain k (barSSet G) n (barCochain k n f) =
      barCochain k (n + 1) (inhomogeneousCochains.d (Rep.trivial k G k) n f) := by
  funext g
  rw [dCochain_apply, barCochain_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (d_trivial_apply f _).symm
  rw [barCochain_apply, edges_δ]

/-- A cochain of positive degree is a coboundary of the classifying space exactly when the
inhomogeneous cochain is one. -/
theorem barCochain_mem_coboundaries_succ {n : ℕ} (f : (Fin (n + 1) → G) → k) :
    barCochain k (n + 1) f ∈ coboundaries k (barSSet G) (n + 1) ↔
      ∃ a, inhomogeneousCochains.d (Rep.trivial k G k) n a = f := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := mem_coboundaries_succ.1 h
    obtain ⟨a, rfl⟩ := (barCochain k (G := G) n).surjective b
    exact ⟨a, (barCochain k (n + 1)).injective ((dCochain_barCochain a).symm.trans hb)⟩
  · rintro ⟨a, rfl⟩
    exact mem_coboundaries_succ.2 ⟨_, dCochain_barCochain a⟩

/-- A cocycle of the group as a cocycle of the classifying space. -/
def barCocycle (n : ℕ) :
    groupCohomology.cocycles (Rep.trivial k G k) n →ₗ[k] cocycles k (barSSet G) n :=
  LinearMap.codRestrict _
    ((barCochain k n).toLinearMap ∘ₗ (groupCohomology.iCocycles (Rep.trivial k G k) n).hom)
    fun z => by
      refine mem_cocycles.2 ((dCochain_barCochain _).trans ?_)
      exact (congrArg (barCochain k (n + 1)) (groupCohomology.TrivialCup.d_iCocycles z)).trans
        (map_zero _)

/-- The cocycles of the group are those of the classifying space. -/
theorem barCocycle_surjective (n : ℕ) : Function.Surjective (barCocycle (G := G) (k := k) n) := by
  rintro ⟨c, hc⟩
  obtain ⟨f, rfl⟩ := (barCochain k (G := G) n).surjective c
  have hf : inhomogeneousCochains.d (Rep.trivial k G k) n f = 0 := by
    apply (barCochain k (n + 1)).injective
    exact ((dCochain_barCochain f).symm.trans (mem_cocycles.1 hc)).trans (map_zero _).symm
  refine ⟨groupCohomology.cocyclesMk (A := Rep.trivial k G k) f hf, Subtype.ext ?_⟩
  exact congrArg (barCochain k n) (groupCohomology.iCocycles_mk (A := Rep.trivial k G k) f hf)

/-- The class on the classifying space of a cocycle of the group. -/
def barCocycleClass (n : ℕ) :
    groupCohomology.cocycles (Rep.trivial k G k) n →ₗ[k] cohomology k (barSSet G) n :=
  ((coboundaries k (barSSet G) n).submoduleOf (cocycles k (barSSet G) n)).mkQ ∘ₗ barCocycle n

/-- A cocycle of the group is null on the classifying space exactly when its class is zero. -/
theorem barCocycleClass_eq_zero_iff {n : ℕ}
    (z : groupCohomology.cocycles (Rep.trivial k G k) n) :
    barCocycleClass (k := k) (G := G) n z = 0 ↔ groupCohomology.π (Rep.trivial k G k) n z = 0 := by
  refine (classOf_eq_zero_iff (a := barCocycle n z)).trans ?_
  change barCochain k n (groupCohomology.iCocycles _ n z) ∈ _ ↔ _
  cases n with
  | zero =>
    constructor
    · intro h
      have hz : (groupCohomology.iCocycles (Rep.trivial k G k) 0 z : (Fin 0 → G) → k) = 0 :=
        (barCochain k 0).injective (((Submodule.mem_bot k).1 h).trans (map_zero _).symm)
      rw [show z = 0 from (ModuleCat.mono_iff_injective (groupCohomology.iCocycles _ 0)).1
        inferInstance
        (hz.trans (map_zero (groupCohomology.iCocycles (Rep.trivial k G k) 0).hom).symm)]
      exact map_zero _
    · intro h
      obtain ⟨g, rfl⟩ := (groupCohomology.TrivialCup.π_eq_zero_iff z).1 h
      rw [groupCohomology.iCocycles_toCocycles,
        (groupCohomology.inhomogeneousCochains _).shape _ _ (by simp)]
      exact (Submodule.mem_bot k).2 (map_zero _)
  | succ m =>
    rw [groupCohomology.TrivialCup.π_eq_zero_iff, CochainComplex.prev_nat_succ]
    refine (barCochain_mem_coboundaries_succ _).trans ⟨?_, ?_⟩
    · rintro ⟨a, ha⟩
      refine ⟨a, (ModuleCat.mono_iff_injective (groupCohomology.iCocycles _ (m + 1))).1
        inferInstance ?_⟩
      rw [groupCohomology.iCocycles_toCocycles, groupCohomology.inhomogeneousCochains.d_def]
      exact ha
    · rintro ⟨a, rfl⟩
      rw [groupCohomology.iCocycles_toCocycles, groupCohomology.inhomogeneousCochains.d_def]
      exact ⟨a, rfl⟩

variable (k G) in
/-- The comparison `H^n(G, k) → H^n(BG; k)`. -/
def barClass (n : ℕ) :
    groupCohomology (Rep.trivial k G k) n →ₗ[k] cohomology k (barSSet G) n :=
  Submodule.liftQ (LinearMap.ker (groupCohomology.π (Rep.trivial k G k) n).hom) (barCocycleClass n)
      (fun _ hz => (barCocycleClass_eq_zero_iff _).2 hz) ∘ₗ
    ((groupCohomology.π (Rep.trivial k G k) n).hom.quotKerEquivOfSurjective
      fun x => groupCohomology_induction_on x fun y => ⟨y, rfl⟩).symm.toLinearMap

/-- The comparison on the class of a cocycle. -/
theorem barClass_π {n : ℕ} (z : groupCohomology.cocycles (Rep.trivial k G k) n) :
    barClass G k n (groupCohomology.π _ n z) = barCocycleClass (k := k) (G := G) n z := by
  have h : ((groupCohomology.π (Rep.trivial k G k) n).hom.quotKerEquivOfSurjective
      fun x => groupCohomology_induction_on x fun y => ⟨y, rfl⟩).symm
        (groupCohomology.π _ n z) = Submodule.Quotient.mk z :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  rw [barClass, LinearMap.comp_apply, LinearEquiv.coe_coe, h]
  rfl

/-- **The cohomology of `BG` is the cohomology of `G`.** -/
theorem bijective_barClass (n : ℕ) : Function.Bijective (barClass G k n) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun a => ?_
    induction a using groupCohomology_induction_on with
    | h z => intro h; rw [barClass_π] at h; exact (barCocycleClass_eq_zero_iff z).1 h
  · intro c
    obtain ⟨c, rfl⟩ := classOf_surjective c
    obtain ⟨z, rfl⟩ := barCocycle_surjective n c
    exact ⟨groupCohomology.π _ n z, barClass_π z⟩

end StableMappingClass.Classifying
