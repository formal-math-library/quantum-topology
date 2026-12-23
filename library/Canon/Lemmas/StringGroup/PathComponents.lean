/-
Path components through generalized loops of dimension zero, induced maps of homotopy classes,
and the spin group as a topological group, with its value on the zero space.
-/
import Canon.Lemmas.HomotopyGroup.Basic
import Canon.Topology.VectorBundle.StringStructure
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Separation.Hausdorff

/-!
# Lemmas for string groups

* `GenLoop.ofPoint`, `GenLoop.homotopic_iff_joined_of_fin_zero`: a generalized loop of dimension
  zero is a point, and two of them are homotopic exactly when the points are joined by a path.
* `GenLoop.bijective_quotientMap_id`, `GenLoop.surjective_quotientMap_fst`: on homotopy classes
  of generalized loops the identity map induces a bijection and the first projection of a product
  a surjection.
* `HomotopyGroup.subsingleton_of_subsingleton_space`: the homotopy groups of a space with at
  most one point are trivial.
* `Function.bijective_of_subsingleton_of_nonempty`: a map between types with at most one element
  is bijective when the source is not empty.
* `InnerProductSpace.finite_cliffordAlgebra`, `InnerProductSpace.isTopologicalGroup_spin`: for
  finite-dimensional `V` the Clifford algebra is a finite module and `Spin(V)` is a topological
  group.
* `InnerProductSpace.eq_one_or_neg_one_of_mem_spin`, `InnerProductSpace.neg_one_mem_spin'`,
  `InnerProductSpace.totallyDisconnectedSpace_spin`, `InnerProductSpace.not_joined_spin`,
  `InnerProductSpace.subsingleton_homotopyGroup_spin`: for `V = 0` the group `Spin(V)` is
  `{1, -1}`, with two path components and trivial homotopy groups in positive degrees.
-/

open scoped unitInterval Topology Topology.Homotopy

namespace GenLoop

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- The generalized loop of dimension zero with value `y`: the cube of dimension zero is a point
and has empty boundary, so no condition is imposed. -/
def ofPoint (x y : X) : Ω^ (Fin 0) X x :=
  ⟨ContinuousMap.const _ y, fun _ ht => ht.elim fun i _ => i.elim0⟩

/-- Two generalized loops of dimension zero are homotopic exactly when their values are joined by
a path. -/
theorem homotopic_iff_joined_of_fin_zero (γ δ : Ω^ (Fin 0) X x) :
    Homotopic γ δ ↔ Joined (γ default) (δ default) := by
  constructor
  · rintro ⟨H⟩
    exact ⟨{ toFun := fun t => H (t, default)
             continuous_toFun := H.continuous.comp (Continuous.prodMk_left default)
             source' := H.apply_zero default
             target' := H.apply_one default }⟩
  · rintro ⟨P⟩
    refine ⟨{ toFun := fun q => P q.1
              continuous_toFun := P.continuous.comp continuous_fst
              map_zero_left := fun y => ?_
              map_one_left := fun y => ?_
              prop' := fun _ y hy => hy.elim fun i _ => i.elim0 }⟩
    · rw [Subsingleton.elim y default]; exact P.source
    · rw [Subsingleton.elim y default]; exact P.target

variable {N : Type*} {Y : Type*} [TopologicalSpace Y]

/-- The image of a generalized loop under the identity map is the loop itself. -/
theorem map_id (γ : Ω^ N X x) : map (ContinuousMap.id X) γ = γ :=
  GenLoop.ext _ _ fun _ => rfl

/-- On homotopy classes of generalized loops the identity map induces a bijection. -/
theorem bijective_quotientMap_id (N : Type*) (x : X) :
    Function.Bijective (Quotient.map (map (N := N) (x := x) (ContinuousMap.id X))
      fun _ _ h => Homotopic.map (ContinuousMap.id X) h) := by
  have key : ∀ c : HomotopyGroup N X x, Quotient.map (map (N := N) (x := x) (ContinuousMap.id X))
      (fun _ _ h => Homotopic.map (ContinuousMap.id X) h) c = c := fun c =>
    Quotient.inductionOn c fun γ => congrArg (Quotient.mk _) (map_id γ)
  exact ⟨fun a b h => by rw [← key a, ← key b]; exact h, fun b => ⟨b, key b⟩⟩

/-- On homotopy classes of generalized loops the first projection of a product induces a
surjection: a loop `δ` of `X` is the image of the loop `(δ, y)`. -/
theorem surjective_quotientMap_fst (N : Type*) (x : X) (y : Y) :
    Function.Surjective (Quotient.map (map (N := N) (x := (x, y)) (ContinuousMap.fst : C(X × Y, X)))
      fun _ _ h => Homotopic.map (ContinuousMap.fst : C(X × Y, X)) h) := by
  intro c
  induction c using Quotient.inductionOn with
  | _ δ =>
    refine ⟨Quotient.mk _ ⟨δ.1.prodMk (ContinuousMap.const _ y), fun t ht => ?_⟩, ?_⟩
    · exact Prod.ext (δ.2 t ht) rfl
    · exact congrArg (Quotient.mk _) (GenLoop.ext _ _ fun _ => rfl)

end GenLoop

/-- The homotopy groups of a space with at most one point are trivial. -/
theorem HomotopyGroup.subsingleton_of_subsingleton_space {N : Type*} {X : Type*}
    [TopologicalSpace X] [Subsingleton X] (x : X) : Subsingleton (HomotopyGroup N X x) := by
  rw [HomotopyGroup.subsingleton_iff]
  intro g
  have hg : g = GenLoop.const := GenLoop.ext _ _ fun _ => Subsingleton.elim _ _
  rw [hg]

/-- A map from a non-empty type with at most one element to a type with at most one element is
bijective. -/
theorem Function.bijective_of_subsingleton_of_nonempty {α β : Type*} [Subsingleton α] [Nonempty α]
    [Subsingleton β] (f : α → β) : Function.Bijective f :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun b => (‹Nonempty α›).elim fun a =>
    ⟨a, Subsingleton.elim _ _⟩⟩

namespace InnerProductSpace

open CliffordAlgebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- For `V = 0` every element of `Spin(V)` is `1` or `-1`. -/
theorem eq_one_or_neg_one_of_mem_spin [Subsingleton V] (x : (CliffordAlgebra (negNormSq V))ˣ)
    (hx : x ∈ spin V) : x = 1 ∨ x = -1 := by
  induction hx using Subgroup.closure_induction with
  | mem s hs =>
    obtain hs | ⟨u, v, hu, -, -⟩ := hs
    · exact Or.inr (Units.ext (by rw [hs, Units.val_neg, Units.val_one]))
    · rw [Subsingleton.elim u 0, norm_zero] at hu
      exact absurd hu zero_ne_one
  | one => exact Or.inl rfl
  | mul a b _ _ ha hb =>
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl (by rw [neg_mul_neg, one_mul])
  | inv a _ ha =>
    rcases ha with rfl | rfl
    · exact Or.inl inv_one
    · exact Or.inr (by rw [inv_neg, inv_one])

/-- The element `-1` of the Clifford algebra lies in `Spin(V)`. -/
theorem neg_one_mem_spin' : (-1 : (CliffordAlgebra (negNormSq V))ˣ) ∈ spin V :=
  Subgroup.subset_closure (Or.inl (by rw [Units.val_neg, Units.val_one]))

/-- For `V = 0` the Clifford algebra maps to the real numbers: the algebra homomorphism that is
zero on `V`. -/
noncomputable def cliffordToReal [Subsingleton V] : CliffordAlgebra (negNormSq V) →ₐ[ℝ] ℝ :=
  CliffordAlgebra.lift (negNormSq V) ⟨0, fun v => by
    rw [Subsingleton.elim v 0, map_zero]; simp⟩

/-- The homomorphism to the real numbers is the identity on scalars, so it tells `1` from `-1`. -/
theorem cliffordToReal_neg_one [Subsingleton V] :
    cliffordToReal (V := V) (-1) = -1 := by
  rw [map_neg, map_one]

/-- For `V = 0` the real-valued map `x ↦ cliffordToReal x` on `Spin(V)` is injective. -/
theorem injective_cliffordToReal_spin [Subsingleton V] :
    Function.Injective fun x : spin V => cliffordToReal (V := V)
      ((x : (CliffordAlgebra (negNormSq V))ˣ) : CliffordAlgebra (negNormSq V)) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  have h' : cliffordToReal (V := V) (x : CliffordAlgebra (negNormSq V)) =
      cliffordToReal (V := V) (y : CliffordAlgebra (negNormSq V)) := h
  have key : ((-1 : ℝ) = 1) → False := by norm_num
  rcases eq_one_or_neg_one_of_mem_spin x hx with rfl | rfl <;>
    rcases eq_one_or_neg_one_of_mem_spin y hy with rfl | rfl
  · rfl
  · rw [Units.val_one, Units.val_neg, Units.val_one, map_one, cliffordToReal_neg_one] at h'
    exact (key h'.symm).elim
  · rw [Units.val_one, Units.val_neg, Units.val_one, map_one, cliffordToReal_neg_one] at h'
    exact (key h').elim
  · rfl

variable [FiniteDimensional ℝ V]

variable (V) in
/-- The Clifford algebra of a finite-dimensional space is a finite module: it is linearly
isomorphic to the exterior algebra, whose homogeneous parts are finite and vanish above the
dimension. -/
theorem finite_cliffordAlgebra : Module.Finite ℝ (CliffordAlgebra (negNormSq V)) := by
  classical
  have hE : Module.Finite ℝ (ExteriorAlgebra ℝ V) := by
    refine ⟨?_⟩
    have hfg : ((⨆ i ∈ Finset.range (Module.finrank ℝ V + 1), ⋀[ℝ]^i V :
        Submodule ℝ (ExteriorAlgebra ℝ V))).FG :=
      Submodule.fg_biSup _ _ fun i _ => Module.Finite.iff_fg.1 inferInstance
    have htop : (⨆ i ∈ Finset.range (Module.finrank ℝ V + 1), ⋀[ℝ]^i V :
        Submodule ℝ (ExteriorAlgebra ℝ V)) = ⊤ := by
      rw [eq_top_iff,
        ← (DirectSum.Decomposition.isInternal fun i : ℕ => ⋀[ℝ]^i V).submodule_iSup_eq_top]
      refine iSup_le fun i => ?_
      rcases Nat.lt_or_ge i (Module.finrank ℝ V + 1) with hi | hi
      · exact le_biSup (fun i => ⋀[ℝ]^i V) (Finset.mem_range.2 hi)
      · have h0 : ⋀[ℝ]^i V = ⊥ := by
          rw [← Submodule.finrank_eq_zero, exteriorPower.finrank_eq]
          exact Nat.choose_eq_zero_of_lt (by omega)
        rw [h0]
        exact bot_le
    rw [← htop]
    exact hfg
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  exact Module.Finite.equiv (CliffordAlgebra.equivExterior (negNormSq V)).symm

variable (V) in
/-- For finite-dimensional `V` the group `Spin(V)` is a topological group: the Clifford algebra
with its module topology is a topological ring, so its group of units is a topological group. -/
theorem isTopologicalGroup_spin : IsTopologicalGroup (spin V) := by
  have := finite_cliffordAlgebra V
  have : IsModuleTopology ℝ (CliffordAlgebra (negNormSq V)) := ⟨rfl⟩
  have : IsTopologicalRing (CliffordAlgebra (negNormSq V)) :=
    IsModuleTopology.isTopologicalRing ℝ _
  infer_instance

/-- For `V = 0` the real-valued map `x ↦ cliffordToReal x` on `Spin(V)` is continuous. -/
theorem continuous_cliffordToReal_spin [Subsingleton V] :
    Continuous fun x : spin V => cliffordToReal (V := V) ((x : (CliffordAlgebra (negNormSq V))ˣ) :
      CliffordAlgebra (negNormSq V)) := by
  have : IsModuleTopology ℝ (CliffordAlgebra (negNormSq V)) := ⟨rfl⟩
  exact (IsModuleTopology.continuous_of_linearMap (cliffordToReal (V := V)).toLinearMap).comp
    (Units.continuous_val.comp continuous_subtype_val)

/-- For `V = 0` the group `Spin(V) = {1, -1}` is totally disconnected. -/
theorem totallyDisconnectedSpace_spin [Subsingleton V] : TotallyDisconnectedSpace (spin V) := by
  have : T2Space (spin V) :=
    T2Space.of_injective_continuous injective_cliffordToReal_spin continuous_cliffordToReal_spin
  have : Finite (spin V) := by
    refine Finite.of_injective (fun x : spin V => (x : (CliffordAlgebra (negNormSq V))ˣ) = 1) ?_
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    have h' : (x = 1) = (y = 1) := h
    have hne : (-1 : (CliffordAlgebra (negNormSq V))ˣ) ≠ 1 := fun h1 => by
      have h2 := congrArg (fun u : (CliffordAlgebra (negNormSq V))ˣ =>
        cliffordToReal (V := V) (u : CliffordAlgebra (negNormSq V))) h1
      simp only [Units.val_neg, Units.val_one, map_one, cliffordToReal_neg_one] at h2
      norm_num at h2
    rcases eq_one_or_neg_one_of_mem_spin x hx with rfl | rfl <;>
      rcases eq_one_or_neg_one_of_mem_spin y hy with rfl | rfl
    · rfl
    · exact (hne ((h' ▸ rfl : (-1 : (CliffordAlgebra (negNormSq V))ˣ) = 1))).elim
    · exact (hne ((h'.symm ▸ rfl : (-1 : (CliffordAlgebra (negNormSq V))ˣ) = 1))).elim
    · rfl
  infer_instance

/-- For `V = 0` the elements `1` and `-1` of `Spin(V)` are not joined by a path. -/
theorem not_joined_spin [Subsingleton V] :
    ¬ Joined (1 : spin V) ⟨-1, neg_one_mem_spin'⟩ := by
  rintro ⟨P⟩
  have := totallyDisconnectedSpace_spin (V := V)
  have h := (isPreconnected_range P.continuous).subsingleton ⟨0, P.source⟩ ⟨1, P.target⟩
  have h2 := congrArg (fun x : spin V => cliffordToReal (V := V)
    ((x : (CliffordAlgebra (negNormSq V))ˣ) : CliffordAlgebra (negNormSq V))) h
  simp only [OneMemClass.coe_one, Units.val_one, map_one, Units.val_neg,
    cliffordToReal_neg_one] at h2
  norm_num at h2

/-- For `V = 0` the homotopy groups of `Spin(V) = {1, -1}` in positive degrees are trivial. -/
theorem subsingleton_homotopyGroup_spin [Subsingleton V] {n : ℕ} (hn : n ≠ 0) (x : spin V) :
    Subsingleton (π_ n (spin V) x) := by
  have := totallyDisconnectedSpace_spin (V := V)
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  exact HomotopyGroup.subsingleton_of_totallyDisconnected x

end InnerProductSpace
