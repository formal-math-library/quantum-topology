import Canon.NumberTheory.Automorphic.FunctionField.Representation

noncomputable section

namespace FunctionFieldRepresentationSanity

open Matrix FunctionField

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F] {E : Type*} [Field E] {n : ℕ}

/-- The trivial representation is automorphic: it is the space of constant functions. -/
theorem isAutomorphicRepresentation_trivial :
    IsAutomorphicRepresentation (Representation.trivial E (GL (Fin n) (AdeleRing k F)) E) := by
  have hc {f : GL (Fin n) (AdeleRing k F) → E} (hf : f ∈ Submodule.span E {1}) (g h) :
      f g = f h := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hf
    rfl
  refine ⟨{ exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun σ => ?_ },
    Submodule.span E {1}, Submodule.span_le.2 (Set.singleton_subset_iff.2
      ⟨fun h g => (one_mul _).symm, ⊤, isOpen_univ, fun _ _ _ => rfl⟩),
    fun h f hf => ?_, fun H _ => ⟨{1}, Set.finite_singleton _, fun f hf _ => hf⟩,
    (LinearMap.proj 1).comp (Submodule.subtype _),
    fun c => ⟨⟨c • 1, Submodule.smul_mem _ c (Submodule.mem_span_singleton_self 1)⟩, mul_one c⟩,
    fun h f f' hf => (hf 1).trans (hc f.2 _ _)⟩
  · exact bot_ne_top (congrArg Subrepresentation.toSubmodule h : (⊥ : Submodule E E) = ⊤)
  · exact (eq_bot_or_eq_top σ.toSubmodule).imp
      (fun h => Subrepresentation.toSubmodule_injective h)
      (fun h => Subrepresentation.toSubmodule_injective h)
  · rwa [show (fun g => f (g * h)) = f from funext fun g => hc hf _ _]

variable {V : Type*} [AddCommGroup V] [Module E V]
  {ρ : Representation E (GL (Fin n) (AdeleRing k F)) V}

/-- A minimal stable space of automorphic forms, such as a cuspidal one, is an automorphic
representation. -/
theorem isAutomorphicRepresentation_of_minimal {W : Submodule E (GL (Fin n) (AdeleRing k F) → E)}
    (hW : W ≤ Submodule.leftEquivariant
      ((↑) : rationalAdelicGL k F n → GL (Fin n) (AdeleRing k F)) 1 ⊓ smoothFunctions k F E n)
    (hs : W.IsRightTranslationStable)
    (ha : ∀ H : Subgroup (GL (Fin n) (AdeleRing k F)),
      IsOpen (H : Set (GL (Fin n) (AdeleRing k F))) →
        ∃ T : Set (GL (Fin n) (AdeleRing k F) → E), T.Finite ∧
          ∀ f ∈ W, (∀ h ∈ H, ∀ g, f (g * h) = f g) → f ∈ Submodule.span E T)
    (h0 : W ≠ ⊥) (hmin : ∀ U ≤ W, U.IsRightTranslationStable → U = ⊥ ∨ U = W) (φ : W ≃ₗ[E] V)
    (hφ : ∀ (h : GL (Fin n) (AdeleRing k F)) (f f' : W), (∀ g, f'.1 g = f.1 (g * h)) →
      φ f' = ρ h (φ f)) : IsAutomorphicRepresentation ρ := by
  refine ⟨{ exists_pair_ne := ⟨⊥, ⊤, fun h => h0 ?_⟩, eq_bot_or_eq_top := fun σ => ?_ }, W, hW, hs,
    ha, φ.toLinearMap, φ.surjective, hφ⟩
  · refine (Submodule.eq_bot_iff _).2 fun f hf => ?_
    have h1 : φ ⟨f, hf⟩ ∈ (⊥ : Submodule E V) :=
      (congrArg Subrepresentation.toSubmodule h : (⊥ : Submodule E V) = ⊤).ge Submodule.mem_top
    exact congrArg Subtype.val (φ.map_eq_zero_iff.1 ((Submodule.mem_bot E).1 h1))
  · have hσ : (σ.toSubmodule.comap φ.toLinearMap).map φ.toLinearMap = σ.toSubmodule :=
      Submodule.map_comap_eq_of_surjective φ.surjective _
    refine (hmin ((σ.toSubmodule.comap φ.toLinearMap).map W.subtype) (W.map_subtype_le _) ?_).imp
      (fun hU => ?_) fun hU => ?_
    · rintro h _ ⟨f, hf, rfl⟩
      refine ⟨⟨_, hs h f f.2⟩, ?_, rfl⟩
      change φ _ ∈ σ.toSubmodule
      rw [hφ h f ⟨_, hs h f f.2⟩ fun _ => rfl]
      exact σ.apply_mem_toSubmodule h hf
    · refine Subrepresentation.toSubmodule_injective (hσ.symm.trans ?_)
      rw [Submodule.map_injective_of_injective W.subtype_injective
        (hU.trans (Submodule.map_bot _).symm), Submodule.map_bot]
      rfl
    · refine Subrepresentation.toSubmodule_injective (hσ.symm.trans ?_)
      rw [Submodule.map_injective_of_injective W.subtype_injective
        (hU.trans W.map_subtype_top.symm), Submodule.map_top, LinearEquiv.range]
      rfl

/-- An automorphic representation is smooth. -/
theorem exists_isOpen_apply_eq (hρ : IsAutomorphicRepresentation ρ) (v : V) :
    ∃ H : Subgroup (GL (Fin n) (AdeleRing k F)), IsOpen (H : Set (GL (Fin n) (AdeleRing k F))) ∧
      ∀ h ∈ H, ρ h v = v := by
  obtain ⟨-, W, hW, hs, -, φ, hφ, hρ⟩ := hρ
  obtain ⟨f, rfl⟩ := hφ v
  obtain ⟨H, hH, hf⟩ := (hW f.2).2
  exact ⟨H, hH, fun h hh => (hρ h f f fun g => (hf h hh g).symm).symm⟩

/-- The central character of an automorphic representation is trivial on the rational scalar
matrices. -/
theorem apply_eq_one_of_mem_center (hρ : IsAutomorphicRepresentation ρ)
    {γ : GL (Fin n) (AdeleRing k F)} (hγ : γ ∈ rationalAdelicGL k F n)
    (hc : γ ∈ Subgroup.center (GL (Fin n) (AdeleRing k F))) : ρ γ = 1 := by
  obtain ⟨-, W, hW, hs, -, φ, hφ, hρ⟩ := hρ
  refine LinearMap.ext fun v => ?_
  obtain ⟨f, rfl⟩ := hφ v
  refine (hρ γ f f fun g => ?_).symm
  rw [Subgroup.mem_center_iff.1 hc g]
  exact (((hW f.2).1 ⟨γ, hγ⟩ g).trans (one_mul _)).symm

end FunctionFieldRepresentationSanity
