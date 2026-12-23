import Canon.Lemmas.StatementNotions.WebsterWilliamson.LineSpace

/-!
# Isometries between lines

For two tuples of lines that depend on a parameter, the tuples of isometries between corresponding
lines are a torus bundle over the space of parameters.
-/

open scoped InnerProductSpace Topology lp
open InnerProductSpace Set

noncomputable section

namespace WebsterWilliamson

/-- The isometry between the lines of two unit vectors that takes the first to the second. -/
def UnitVector.isometry (u v : UnitVector) : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := rankOne ℂ v.1 u.1

namespace UnitVector

theorem isometry_smul_right (c : Circle) (u v : UnitVector) :
    u.isometry (c • v) = (c : ℂ) • u.isometry v :=
  DFunLike.congr_fun (map_smul (rankOne ℂ) (c : ℂ) v.1) u.1

theorem isometry_smul_left (c : Circle) (u v : UnitVector) :
    (c • u).isometry v = ((c⁻¹ : Circle) : ℂ) • u.isometry v := by
  rw [Circle.coe_inv_eq_conj]
  exact map_smulₛₗ (rankOne ℂ v.1) (c : ℂ) u.1

theorem isometry_apply (u v : UnitVector) : u.isometry v u.1 = v.1 := by
  rw [isometry, rankOne_apply, inner_self_eq_norm_sq_to_K, u.2, RCLike.ofReal_one, one_pow]
  exact one_smul ℂ _

theorem isometry_ne_zero (u v : UnitVector) : u.isometry v ≠ 0 := fun h ↦ by
  have h' := u.isometry_apply v
  rw [h] at h'
  simpa [← h'] using v.2

end UnitVector

variable {X ι : Type*} [TopologicalSpace X]

/-- The tuples of isometries from the lines of one tuple to those of another. -/
abbrev LineIsometries (ℓ m : ι → C(X, Line)) : Type _ :=
  {z : X × (ι → ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) // ∀ k, ∃ u v : UnitVector,
    u.line = ℓ k z.1 ∧ v.line = m k z.1 ∧ z.2 k = u.isometry v}

namespace LineIsometries

variable {ℓ m : ι → C(X, Line)}

/-- The parameter of a tuple of isometries. -/
def base : C(LineIsometries ℓ m, X) := ⟨fun z ↦ z.1.1, continuous_fst.comp continuous_subtype_val⟩

instance : MulAction (ι → Circle) (LineIsometries ℓ m) where
  smul c z := ⟨(z.1.1, fun k ↦ (c k : ℂ) • z.1.2 k), fun k ↦ by
    obtain ⟨u, v, hu, hv, h⟩ := z.2 k
    exact ⟨u, c k • v, hu, (UnitVector.line_smul _ _).trans hv, by
      rw [UnitVector.isometry_smul_right, ← h]⟩⟩
  one_smul z := Subtype.ext (Prod.ext rfl (funext fun k ↦ one_smul ℂ _))
  mul_smul c c' z := Subtype.ext (Prod.ext rfl (funext fun k ↦ mul_smul (c k : ℂ) (c' k : ℂ) _))

instance : ContinuousSMul (ι → Circle) (LineIsometries ℓ m) where
  continuous_smul := by
    refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (continuous_pi fun k ↦ ?_)) _
    have hc : Continuous ((↑) : Circle → ℂ) := continuous_subtype_val
    exact (hc.comp ((continuous_apply k).comp continuous_fst)).smul
      ((continuous_apply k).comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))

theorem eq_one_of_smul_eq {c : ι → Circle} {z : LineIsometries ℓ m} (h : c • z = z) : c = 1 := by
  refine funext fun k ↦ Circle.ext ?_
  obtain ⟨u, v, -, -, hz⟩ := z.2 k
  have h1 : (c k : ℂ) • u.isometry v = (1 : ℂ) • u.isometry v := by
    rw [← hz, one_smul]
    exact congrFun (congrArg (fun z : LineIsometries ℓ m ↦ z.1.2) h) k
  exact smul_left_injective ℂ (u.isometry_ne_zero v) h1

theorem base_eq_iff (z z' : LineIsometries ℓ m) :
    base z = base z' ↔ ∃ c : ι → Circle, z' = c • z := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ rfl⟩
  have hk (k : ι) : ∃ c : Circle, z'.1.2 k = (c : ℂ) • z.1.2 k := by
    obtain ⟨u, v, hu, hv, hz⟩ := z.2 k
    obtain ⟨u', v', hu', hv', hz'⟩ := z'.2 k
    obtain ⟨a, rfl⟩ := (UnitVector.line_eq_iff u u').1
      (hu.trans ((congrArg (ℓ k) h).trans hu'.symm))
    obtain ⟨b, rfl⟩ := (UnitVector.line_eq_iff v v').1
      (hv.trans ((congrArg (m k) h).trans hv'.symm))
    refine ⟨a⁻¹ * b, ?_⟩
    rw [hz, hz', UnitVector.isometry_smul_left, UnitVector.isometry_smul_right, Circle.coe_mul,
      mul_smul]
  choose c hc using hk
  exact ⟨c, Subtype.ext (Prod.ext h.symm (funext hc))⟩

theorem base_surjective : Function.Surjective (base : LineIsometries ℓ m → X) := by
  intro x
  choose u hu using fun k ↦ UnitVector.line_surjective (ℓ k x)
  choose v hv using fun k ↦ UnitVector.line_surjective (m k x)
  exact ⟨⟨(x, fun k ↦ (u k).isometry (v k)), fun k ↦ ⟨u k, v k, hu k, hv k, rfl⟩⟩, rfl⟩

theorem isClosedMap_base [Finite ι] : IsClosedMap (base : LineIsometries ℓ m → X) := by
  refine isClosedMap_of_compact_family (K := ι → Circle) fun x ↦ ?_
  choose N hN s hs hs' using fun k ↦ UnitVector.exists_local_unitVector (ℓ k x)
  choose M hM t ht ht' using fun k ↦ UnitVector.exists_local_unitVector (m k x)
  let W : Set X := {y | ∀ k, ℓ k y ∈ N k ∧ m k y ∈ M k}
  have hW : W ∈ 𝓝 x := Filter.eventually_all.2 fun k ↦
    ((ℓ k).continuous.continuousAt.eventually (hN k)).and
      ((m k).continuous.continuousAt.eventually (hM k))
  let σ (y : W) : LineIsometries ℓ m :=
    ⟨(y.1, fun k ↦ (s k ⟨_, (y.2 k).1⟩).isometry (t k ⟨_, (y.2 k).2⟩)),
      fun k ↦ ⟨_, _, hs' k _, ht' k _, rfl⟩⟩
  have hσ : Continuous σ := by
    refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (continuous_pi fun k ↦ ?_)) _
    have h1 : Continuous fun y : W ↦ s k ⟨_, (y.2 k).1⟩ :=
      (hs k).comp (((ℓ k).continuous.comp continuous_subtype_val).subtype_mk _)
    have h2 : Continuous fun y : W ↦ t k ⟨_, (y.2 k).2⟩ :=
      (ht k).comp (((m k).continuous.comp continuous_subtype_val).subtype_mk _)
    exact continuous_rankOne (continuous_subtype_val.comp h2) (continuous_subtype_val.comp h1)
  refine ⟨W, hW, fun y c ↦ c • σ y, continuous_snd.smul (hσ.comp continuous_fst), fun y ↦ ?_⟩
  ext z
  rw [mem_preimage, mem_singleton_iff, mem_range]
  exact eq_comm.trans ((base_eq_iff (σ y) z).trans (exists_congr fun c ↦ eq_comm))

end LineIsometries

end WebsterWilliamson
