import Canon.Bridge.Proofs.Export.Skein.NegligibleMatchings
import Canon.TemperleyLieb.JonesWenzl

/-!
# The Temperley–Lieb category and algebras of the proofs

Some proofs use a Temperley–Lieb category of their own, `Canon.TLCat`, whose diagrams are the
planar matchings. `Diagram.toMatching` reads an official diagram as the planar matching with the
same arcs. Its linear extension `homEquiv` is an isomorphism from the morphisms of the official
category onto those of the proofs, and it respects identities and composition. This file shows that
it also respects juxtaposition, the generators of the Temperley–Lieb algebras, internal clasps and
the trace.

## Main results

* `Published3.Links.TemperleyLieb.homEquiv_id`, `homEquiv_comp`: `homEquiv` is functorial.
* `Published3.Links.TemperleyLieb.homEquiv_tensorLin`: juxtaposition of morphisms is the same.
* `Published3.Links.TemperleyLieb.algEquiv_gen`: the generators correspond under the isomorphism
  `algEquiv` of the Temperley–Lieb algebras.
* `Published3.Links.TemperleyLieb.isInternalClasp_algEquiv_iff`: so do the internal clasps.
* `Published3.Links.TemperleyLieb.closureTrace_homEquiv`: the traces agree.
-/

noncomputable section

open CategoryTheory TemperleyLiebB

namespace Published3.Links.TemperleyLieb

universe u

variable {k : Type u} [CommRing k] (δ : k) {l m n m' n' : ℕ}

/-- The isomorphism from the morphisms of the official Temperley–Lieb category to those of the
proofs that reads each diagram as the planar matching with the same arcs. -/
def homEquiv (m n : ℕ) :
    (TLCat.obj k δ m ⟶ TLCat.obj k δ n) ≃ₗ[k] (Canon.TLCat.of δ m ⟶ Canon.TLCat.of δ n) :=
  (Finsupp.domLCongr Diagram.toMatching : (Diagram m n →₀ k) ≃ₗ[k] (Canon.PlanarMatching m n →₀ k))

/-- `homEquiv` sends a multiple of a diagram to the same multiple of the planar matching with the
same arcs. -/
theorem homEquiv_single (D : Diagram m n) (r : k) :
    homEquiv δ m n (Finsupp.single D r) = Finsupp.single (Diagram.toMatching D) r :=
  Finsupp.domLCongr_single _ _ _

/-- `homEquiv` sends a diagram to the planar matching with the same arcs. -/
theorem homEquiv_diagram (D : Diagram m n) :
    homEquiv δ m n (Finsupp.single D (1 : k)) = Canon.TL.diagram δ (Diagram.toMatching D) :=
  homEquiv_single δ D 1

/-- `homEquiv` respects identities. -/
theorem homEquiv_id (n : ℕ) : homEquiv δ n n (𝟙 (TLCat.obj k δ n)) = 𝟙 (Canon.TLCat.of δ n) :=
  (homEquiv_diagram δ (Diagram.id n)).trans (congrArg _ Diagram.toMatching_id)

/-- `homEquiv` respects composition, with the factors of the closed loops. -/
theorem homEquiv_comp (f : TLCat.obj k δ l ⟶ TLCat.obj k δ m)
    (g : TLCat.obj k δ m ⟶ TLCat.obj k δ n) :
    homEquiv δ l n (f ≫ g) = homEquiv δ l m f ≫ homEquiv δ m n g := by
  let L : (Diagram l m →₀ k) →ₗ[k] (Diagram m n →₀ k) →ₗ[k]
      (Canon.TLCat.of δ l ⟶ Canon.TLCat.of δ n) :=
    (compose δ).compr₂ (homEquiv δ l n).toLinearMap
  let R : (Diagram l m →₀ k) →ₗ[k] (Diagram m n →₀ k) →ₗ[k]
      (Canon.TLCat.of δ l ⟶ Canon.TLCat.of δ n) :=
    (Linear.comp _ _ _).compl₁₂ (homEquiv δ l m).toLinearMap (homEquiv δ m n).toLinearMap
  suffices h : L = R from LinearMap.congr_fun (LinearMap.congr_fun h f) g
  refine Finsupp.lhom_ext fun D a => Finsupp.lhom_ext fun E b => ?_
  refine (congrArg (homEquiv δ l n) (compose_single_single δ D E a b)).trans ?_
  refine Eq.trans ?_ (congrArg₂ CategoryStruct.comp (homEquiv_single δ D a)
    (homEquiv_single δ E b)).symm
  refine (homEquiv_single δ _ _).trans (Eq.trans ?_ (Canon.TLCat.single_comp_single _ _ _ _).symm)
  rw [Diagram.toMatching_comp, Diagram.loopCount_toMatching]

/-- Two diagrams side by side have the arcs of their planar matchings side by side. -/
theorem toMatching_tensor (D : Diagram m n) (E : Diagram m' n') :
    Diagram.toMatching (D.tensor E) = (Diagram.toMatching D).tensor (Diagram.toMatching E) :=
  rfl

/-- **Juxtaposition of morphisms is the same**: the official one goes to that of the proofs. -/
theorem homEquiv_tensorLin (f : Diagram m n →₀ k) (g : Diagram m' n' →₀ k) :
    homEquiv δ (m + m') (n + n') (tensorLin f g) =
      Canon.TL.tensorHom δ (homEquiv δ m n f) (homEquiv δ m' n' g) := by
  rw [Canon.TL.tensorHom_eq]
  let L : (Diagram m n →₀ k) →ₗ[k] (Diagram m' n' →₀ k) →ₗ[k]
      (Canon.TLCat.of δ (m + m') ⟶ Canon.TLCat.of δ (n + n')) :=
    tensorLin.compr₂ (homEquiv δ (m + m') (n + n')).toLinearMap
  let R : (Diagram m n →₀ k) →ₗ[k] (Diagram m' n' →₀ k) →ₗ[k]
      (Canon.TLCat.of δ (m + m') ⟶ Canon.TLCat.of δ (n + n')) :=
    Canon.TL.tensorHomBilin.compl₁₂ (homEquiv δ m n).toLinearMap (homEquiv δ m' n').toLinearMap
  suffices h : L = R from LinearMap.congr_fun (LinearMap.congr_fun h f) g
  refine Finsupp.lhom_ext fun D a => Finsupp.lhom_ext fun E b => ?_
  have hR : R (Finsupp.single D a) (Finsupp.single E b) =
      Canon.TL.tensorHom δ (Finsupp.single (Diagram.toMatching D) a)
        (Finsupp.single (Diagram.toMatching E) b) := by
    rw [Canon.TL.tensorHom_eq, ← homEquiv_single, ← homEquiv_single]
    rfl
  rw [hR, Canon.TL.tensorHom_single]
  refine (congrArg (homEquiv δ (m + m') (n + n')) (tensorLin_single_single D E a b)).trans ?_
  exact homEquiv_single δ (D.tensor E) (a * b)

/-- The official diagram of a generator has the arcs of the diagram `Canon.PlanarMatching.capCup` of
the proofs. -/
theorem toMatching_cupCap (i : ℕ) (h : i + 1 < n) :
    Diagram.toMatching (Diagram.cupCap i h) = Canon.PlanarMatching.capCup ⟨i, by omega⟩ := by
  refine Canon.PlanarMatching.ext (funext fun x => ?_)
  change cupCapPartner i h x = Canon.PlanarMatching.capCupPartner ⟨i, by omega⟩ x
  rcases x with j | j <;>
    simp only [cupCapPartner, Canon.PlanarMatching.capCupPartner, Sum.elim_inl, Sum.elim_inr,
      Equiv.swap_apply_def, Fin.ext_iff] <;>
    split_ifs <;> first | rfl | omega

/-- The isomorphism of the Temperley–Lieb algebras that reads each diagram as the planar matching
with the same arcs. -/
def algEquiv (n : ℕ) : TL k δ n ≃ₐ[k] Canon.TemperleyLieb δ n :=
  AlgEquiv.ofLinearEquiv (homEquiv δ n n) (homEquiv_id δ n) fun x y => homEquiv_comp δ y x

/-- `algEquiv` sends the basis vector of a diagram to the planar matching with the same arcs. -/
theorem algEquiv_basis (D : Diagram n n) :
    algEquiv δ n (TL.basis k δ n D) = Canon.TL.diagram δ (Diagram.toMatching D) :=
  (congrArg (homEquiv δ n n) (congrFun Finsupp.coe_basisSingleOne D)).trans (homEquiv_diagram δ D)

/-- **The generators of the Temperley–Lieb algebras agree**: the official generator on the strands
`i` and `i + 1` goes to the generator with the same index. -/
theorem algEquiv_gen (i : ℕ) (h : i + 1 < n) :
    algEquiv δ n (TL.gen k δ i h) = Canon.TL.e δ ⟨i, by omega⟩ :=
  (algEquiv_basis δ _).trans (congrArg _ (toMatching_cupCap i h))

/-- The coefficients of the identity diagram agree. -/
theorem idCoeff_algEquiv (x : TL k δ n) : Canon.TL.idCoeff (algEquiv δ n x) = TL.eps k δ n x := by
  classical
  refine LinearMap.congr_fun (f := Canon.TL.idCoeff ∘ₗ (algEquiv δ n).toLinearMap)
    (g := TL.eps k δ n) ((TL.basis k δ n).ext fun D => ?_) x
  change Canon.TL.idCoeff (algEquiv δ n (TL.basis k δ n D)) = _
  rw [algEquiv_basis, Canon.TL.idCoeff_diagram, TL.eps, Module.Basis.coord_apply,
    Module.Basis.repr_self_apply, ← Diagram.toMatching_id]
  simp only [Diagram.toMatching.injective.eq_iff]

/-- The basis vector of the identity diagram is the unit of the official Temperley–Lieb algebra. -/
theorem basis_id (n : ℕ) : TL.basis k δ n (Diagram.id n) = 1 :=
  congrFun Finsupp.coe_basisSingleOne (Diagram.id n)

variable {δ}

/-- **The internal clasps agree**: an element is an official internal clasp exactly when its image
is an internal clasp of the proofs. -/
theorem isInternalClasp_algEquiv_iff (P : TL k δ n) :
    Canon.TL.IsInternalClasp (algEquiv δ n P) ↔ TemperleyLiebB.IsInternalClasp P := by
  have hmul (D : Diagram n n) :
      algEquiv δ n P * End.of (Canon.TL.diagram δ (Diagram.toMatching D)) = 0 ↔
        P * TL.basis k δ n D = 0 := by
    have h := map_mul (algEquiv δ n) P (TL.basis k δ n D)
    rw [algEquiv_basis] at h
    exact (iff_of_eq (congrArg (· = 0) h)).symm.trans (map_eq_zero_iff _ (algEquiv δ n).injective)
  constructor
  · refine fun h => ⟨(idCoeff_algEquiv δ P).symm.trans h.1, fun D hD => (hmul D).1 (h.2 _ ?_)⟩
    intro hD'
    rw [Diagram.toMatching.injective (hD'.trans Diagram.toMatching_id.symm)] at hD
    exact hD (basis_id δ n)
  · refine fun h => ⟨(idCoeff_algEquiv δ P).trans h.1, fun D hD => ?_⟩
    obtain ⟨D, rfl⟩ := Diagram.toMatching.surjective D
    rcases subsingleton_or_nontrivial k with hk | hk
    · have := Module.subsingleton k (TL k δ n)
      exact (hmul D).2 (Subsingleton.elim _ _)
    · refine (hmul D).2 (h.2 D fun h1 => hD ?_)
      rw [(TL.basis k δ n).injective (h1.trans (basis_id δ n).symm), Diagram.toMatching_id]

/-- **The traces agree**: the trace of the proofs, which closes up all strands, is the official
Markov trace. -/
theorem closureTrace_homEquiv (x : TLCat.obj k δ n ⟶ TLCat.obj k δ n) :
    Canon.TL.closureTrace (homEquiv δ n n x) = markovTrace k δ n x := by
  let L : (Diagram n n →₀ k) →ₗ[k] k := Canon.TL.closureTrace ∘ₗ (homEquiv δ n n).toLinearMap
  let R : (Diagram n n →₀ k) →ₗ[k] k := markovTrace k δ n
  suffices h : L = R from LinearMap.congr_fun h x
  refine Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_
  refine (congrArg Canon.TL.closureTrace (homEquiv_diagram δ D)).trans
    (Eq.trans ?_ (markovTrace_single D 1).symm)
  rw [Canon.TL.closureTrace_diagram, Export.closureCount_toMatching, one_mul]

end Published3.Links.TemperleyLieb
