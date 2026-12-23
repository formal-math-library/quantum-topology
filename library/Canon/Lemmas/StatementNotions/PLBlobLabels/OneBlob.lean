import Canon.Lemmas.StatementNotions.PLBlobLabels.Diagrams
import Canon.StatementNotions.SignedTuples

/-!
# Diagrams with one blob

## Main results

* `PLBlob.LocalRelations.exists_augmentation`: the sum of the coefficients of the label.
* `PLBlob.SignedTuples.exists_functional_one`: functionals on the chains with one entry.
-/

open CategoryTheory Function Opposite

universe w

noncomputable section

namespace PLBlob

namespace SignedTuples

variable {k : Type w} [CommRing k] {β : Type*}

/-- The tuple with one entry. -/
abbrev one (b : β) : Fin 1 ↪ β := ⟨fun _ => b, fun _ _ _ => Subsingleton.elim _ _⟩

theorem mem_one {b c : β} : c ∈ entries (one b) ↔ c = b := by
  simp only [entries, Finset.mem_map, Finset.mem_univ, true_and, Unique.exists_iff]
  exact eq_comm

/-- A functional on the labels of one entry, extended by zero. -/
theorem exists_functional_one {V : (Finset β)ᵒᵖ ⥤ ModuleCat.{w} k} (b : β)
    (g : V.obj (op (entries (one b))) →ₗ[k] k) : ∃ φ : Chains V 1 →ₗ[k] k,
      (∀ y, φ (gen V (one b) subset_rfl y) = g y) ∧
      ∀ B ≠ one b, ∀ y, φ (gen V B subset_rfl y) = 0 := by
  classical
  let f (B : Fin 1 ↪ β) : V.obj (op (entries B)) →ₗ[k] k := if h : B = one b then h ▸ g else 0
  refine ⟨lift f fun B σ x => ?_, fun y => ?_, fun B hB y => ?_⟩
  · obtain rfl := Subsingleton.elim σ 1
    rw [Equiv.Perm.sign_one, Units.val_one, one_smul]
    exact congrArg (f B) (res_refl V _ x)
  · rw [lift_gen, res_refl]
    simp [f]
  · rw [lift_gen, res_refl]
    simp [f, hB]

end SignedTuples

namespace LocalRelations

open SignedTuples

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {K : Type w} [CommRing K]

/-- The sum of the coefficients of the label of the blob `b`. -/
theorem exists_augmentation (U : LocalRelations S K) (C : Set (S.Field X.boundary)) (b : Blob X) :
    ∃ g : U.Labels C (entries (one b)) →ₗ[K] K, ∀ x v, U.IsDiagram C (entries (one b)) x v →
      g (U.diagram C (entries (one b)) x v) = Finsupp.linearCombination K (fun _ => 1) (v b) := by
  classical
  have hb : Minimal (· ∈ entries (one b)) b := ⟨mem_one.2 rfl, fun c hc _ => (mem_one.1 hc).ge⟩
  refine IsMultilinear.exists_lift (f := fun _ v => Finsupp.linearCombination K (fun _ => 1) (v b))
    fun x v hx => ⟨fun v' h => congrArg _ (h b hb), fun t ht => ⟨fun _ => rfl, ?_⟩⟩
  obtain rfl : t = b := mem_one.1 ht.1
  exact ⟨Finsupp.linearCombination K (fun _ => 1) ∘ₗ Submodule.subtype _, fun u => by simp⟩

end LocalRelations

end PLBlob

end
