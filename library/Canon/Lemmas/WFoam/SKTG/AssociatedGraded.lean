/-
The chord diagrams are the associated graded structure of the knotted trivalent graphs.
-/
import Canon.Lemmas.WFoam.Symbol.GradedOperations

/-!
# The associated graded structure of the signed knotted trivalent graphs

Bar-Natan and Dancso define `𝒜ᵘ` as the associated graded structure of the signed knotted trivalent
graphs and describe it by chord diagrams on their skeleta: a chord is a double point, a positive
crossing minus a negative one.  A homomorphic expansion with values in chord diagrams shows that the
two agree, with all operations: the signs of an orientation switch, the sum over the two copies of
an unzipped edge, and the gluings are what the operations on knotted graphs induce on the quotients
`Iᵐ / Iᵐ⁺¹`.

## Main result

* `WFoamB.isHomomorphicExpansionU_iff`
-/

/-- A linear map acts on sequences, degree by degree, as a multilinear map of one variable. -/
theorem LinearMap.exists_multilinearMap_one {K W : Type*} [CommRing K] [AddCommGroup W]
    [Module K W] (a : W →ₗ[K] W) : ∃ ν : MultilinearMap K (fun _ : Fin 1 => W) W,
      ∀ (x : Fin 1 → ℕ → W) m,
        a (x 0 m) = ∑ t ∈ Finset.Nat.antidiagonalTuple 1 m, ν fun i => x i (t i) :=
  ⟨.ofSubsingleton K W W 0 a, fun x m => by
    rw [Finset.Nat.antidiagonalTuple_one, Finset.sum_singleton]
    rfl⟩

/-- A bilinear map acts on sequences, degree by degree, as a multilinear map of two variables. -/
theorem LinearMap.exists_multilinearMap_two {K W : Type*} [CommRing K] [AddCommGroup W]
    [Module K W] (b : W →ₗ[K] W →ₗ[K] W) : ∃ ν : MultilinearMap K (fun _ : Fin 2 => W) W,
      ∀ (x : Fin 2 → ℕ → W) m, ∑ t ∈ Finset.antidiagonal m, b (x 0 t.1) (x 1 t.2) =
        ∑ t ∈ Finset.Nat.antidiagonalTuple 2 m, ν fun i => x i (t i) :=
  ⟨((MultilinearMap.ofSubsingletonₗ K K W W (0 : Fin 1)).toLinearMap ∘ₗ b).uncurryLeft,
    fun x m => by
      rw [Finset.Nat.antidiagonalTuple_two, Finset.sum_map]
      rfl⟩

namespace WFoamB

open SKTG IsHomomorphicExpansionU

/-- The operations on chord diagrams on the skeleta of knotted trivalent graphs are multilinear,
degree by degree. -/
theorem exists_multilinearMap_au_op (K : Type*) [Field K] (β : sKTGSig.Op) :
    ∃ ν : MultilinearMap K (fun _ : Fin (sKTGSig.dom β).length => ChordSpace.Raw K)
        (ChordSpace.Raw K), ∀ x m, ((Au K).op β x m).1 =
      ∑ t ∈ Finset.Nat.antidiagonalTuple (sKTGSig.dom β).length m, ν fun i => (x i (t i)).1 := by
  rcases β with i | j
  · obtain ⟨ν, hν⟩ := (ChordSpace.aux K i.1).exists_multilinearMap_one
    exact ⟨ν, fun x m => hν (fun i m => (x i m).1) m⟩
  · obtain ⟨ν, hν⟩ := (ChordSpace.bin K j.1.1).exists_multilinearMap_two
    exact ⟨ν, fun x m => hν (fun i m => (x i m).1) m⟩

variable {K : Type*} [Field K] {Z : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}

/-- **Homomorphic expansions of the signed knotted trivalent graphs take their values in the
associated graded structure**, which the chord diagrams are.  A family `Z` with values in chord
diagrams is a homomorphic expansion exactly when there is an isomorphism `e` from the chord diagrams
onto the associated graded structure such that

* `e` sends a chord diagram to the class of the combination of graphs in which each chord becomes a
  positive crossing minus a negative crossing;
* `e` turns the operations on chord diagrams into those of the associated graded structure;
* `e ∘ Z` is an expansion and commutes with the operations. -/
theorem isHomomorphicExpansionU_iff :
    IsHomomorphicExpansionU K Z ↔ ∃ e : ∀ m α, ChordSpace K α m ≃ₗ[K] sKTG.GradPiece K m α,
      (∀ m α (g : Singular m α.1), ∃ h,
        e m α (symbol K m α g) = sKTG.gradMk K m α ⟨resolution K m α.1 g, h⟩) ∧
      (∀ β (x : ∀ i, (Au K).Obj ((sKTGSig.dom β).get i)) f,
        (∀ i j, sKTG.gradMk K j _ (f i j) = e j _ (x i j)) → ∀ m, e m _ ((Au K).op β x m) =
          sKTG.gradMk K m _ ⟨_, AlgStructure.sum_opLin_mem β f m⟩) ∧
      sKTG.IsExpansion K (fun α x m => e m α (Z α x m)) ∧
      ∀ β a f, (∀ i j, sKTG.gradMk K j _ (f i j) = e j _ (Z _ (a i) j)) → ∀ m,
        e m _ (Z _ (sKTG.op β a) m) =
          sKTG.gradMk K m _ ⟨_, AlgStructure.sum_opLin_mem β f m⟩ := by
  constructor
  · rintro ⟨⟨π, hπ, hA⟩, hop⟩
    obtain ⟨e, he, hE⟩ := hA.exists_equiv
    obtain rfl : π = fun m α => (e m α).toLinearMap :=
      funext₂ fun m α => LinearMap.ext fun a => (he m α a).symm
    have h (β) (x : ∀ i, (Au K).Obj ((sKTGSig.dom β).get i)) f
        (hf : ∀ i j, sKTG.gradMk K j _ (f i j) = e j _ (x i j)) (m) :
        e m _ ((Au K).op β x m) =
          sKTG.gradMk K m _ ⟨_, AlgStructure.sum_opLin_mem β f m⟩ := by
      obtain ⟨ν, hν⟩ := exists_multilinearMap_au_op K β
      exact hA.proj_op (ι := fun m α => (ChordSpace K α m).subtype)
        (fun _ _ => Subtype.val_injective) hν (hop β) hf m
    exact ⟨e, hπ, h, hE, fun β a f hf m => hop β a ▸ h β _ f hf m⟩
  · rintro ⟨e, he, hAu, hE, hZ⟩
    refine ⟨⟨fun m α => (e m α).toLinearMap, he, AlgStructure.isAExpansion_iff.2
      ⟨fun m α => (e m α).bijective, hE⟩⟩, fun β a => funext fun m => ?_⟩
    choose f hf using fun i j =>
      Submodule.mkQ_surjective _ (e j ((sKTGSig.dom β).get i) (Z _ (a i) j))
    exact (e m _).injective ((hZ β a f hf m).trans (hAu β _ f hf m).symm)

end WFoamB
