import Canon.Lemmas.Links5.Proofs.LambdaLattice.EvenModel
import Canon.Lemmas.Links5.Proofs.LambdaLattice.PowerModel
import Canon.Lemmas.Links5.Proofs.LambdaLattice.TensorPower

/-!
# The λ-lattice of an object of a module category in the two parts of the library
-/

universe v u

namespace Links5

open TensorCat CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory
open Canon (tensorPow tensorPowSuccIso)
open Canon.Subfactor.StandardLambdaLattice (evalLast insertLast mulFirst)

/-- Conjugation by an isomorphism. -/
def isoConj {D : Type*} [Category* D] [Preadditive D] [Linear ℂ D] {Y Z : D} (e : Y ≅ Z) :
    End Z ≃ₐ[ℂ] End Y where
  toFun f := e.hom ≫ f ≫ e.inv
  invFun g := e.inv ≫ g ≫ e.hom
  left_inv f := by
    change e.inv ≫ (e.hom ≫ f ≫ e.inv) ≫ e.hom = f
    simp
  right_inv g := by
    change e.hom ≫ (e.inv ≫ g ≫ e.hom) ≫ e.inv = g
    simp
  map_mul' f g := by
    change e.hom ≫ (g ≫ f) ≫ e.inv = (e.hom ≫ g ≫ e.inv) ≫ e.hom ≫ f ≫ e.inv
    simp
  map_add' f g := by
    change e.hom ≫ (f + g) ≫ e.inv = e.hom ≫ f ≫ e.inv + e.hom ≫ g ≫ e.inv
    rw [Preadditive.add_comp, Preadditive.comp_add]
  commutes' c := by
    change e.hom ≫ (c • 𝟙 Z) ≫ e.inv = c • 𝟙 Y
    rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.hom_inv_id]

/-- Conjugation by a unitary commutes with adjoints. -/
theorem isoConj_dagger {D : Type*} [Category* D] [Preadditive D] [Linear ℂ D] [DaggerCategory D]
    {Y Z : D} (e : Y ≅ Z) (he : dagger e.hom = e.inv) (f : Z ⟶ Z) :
    isoConj e (dagger f) = dagger (isoConj e f : Y ⟶ Y) := by
  change e.hom ≫ dagger f ≫ e.inv = dagger (e.hom ≫ f ≫ e.inv)
  rw [dagger_comp, dagger_comp, he, dagger_inv_of_dagger_hom e he, Category.assoc]

/-- Conjugation by an isomorphism of modules preserves and reflects linearity. -/
theorem isoConj_comm_iff {D : Type*} [Category* D] [MonoidalCategory D] [Preadditive D]
    [Linear ℂ D] {B A Y Z : D} (b : B ≅ A) (e : Y ≅ Z) {m : B ⊗ Y ⟶ Y} {m' : A ⊗ Z ⟶ Z}
    (h : B ◁ e.hom ≫ b.hom ▷ Z ≫ m' = m ≫ e.hom) (f : Z ⟶ Z) :
    B ◁ (isoConj e f : Y ⟶ Y) ≫ m = m ≫ isoConj e f ↔ A ◁ f ≫ m' = m' ≫ f := by
  have h1 : m = B ◁ e.hom ≫ b.hom ▷ Z ≫ m' ≫ e.inv := by
    rw [← Category.comp_id m, ← e.hom_inv_id, ← reassoc_of% h]
  have h2 : B ◁ (isoConj e f : Y ⟶ Y) ≫ m = B ◁ e.hom ≫ b.hom ▷ Z ≫ (A ◁ f ≫ m') ≫ e.inv := by
    change B ◁ (e.hom ≫ f ≫ e.inv) ≫ m = _
    rw [h1]
    simp only [whiskerLeft_comp, Category.assoc, whiskerLeft_inv_hom_assoc, whisker_exchange_assoc]
  have h3 : m ≫ (isoConj e f : Y ⟶ Y) = B ◁ e.hom ≫ b.hom ▷ Z ≫ (m' ≫ f) ≫ e.inv := by
    change m ≫ e.hom ≫ f ≫ e.inv = _
    rw [← reassoc_of% h, Category.assoc]
  rw [h2, h3, cancel_epi, cancel_epi, cancel_mono]

/-- Through the comparison with the tensor powers of `A ≅ X ⊗ X̄`, tensoring with `A` on the left is
tensoring with `X ⊗ X̄`. -/
theorem isoConj_whiskerLeft {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] {M : Type u} [Category.{v} M] [MonoidalLeftAction C M] {X : M}
    {conj : M ⥤ C} [conj.LeftLinear C] {A : C} (b : conj.obj X ≅ A) (n : ℕ)
    (f : tensorPow A n ⟶ tensorPow A n) : isoConj (evenPower b (n + 1)) (A ◁ f) =
      (evenLeft C X conj n).hom ≫
        conj.obj X ◁ (isoConj (evenPower b n) f : evenObj C X conj n ⟶ _) ≫
          (evenLeft C X conj n).inv := by
  change ((evenLeft C X conj n).hom ≫ b.hom ▷ evenObj C X conj n ≫ A ◁ (evenPower b n).hom) ≫
      A ◁ f ≫ (A ◁ (evenPower b n).inv ≫ b.inv ▷ evenObj C X conj n) ≫ (evenLeft C X conj n).inv =
    (evenLeft C X conj n).hom ≫ conj.obj X ◁ ((evenPower b n).hom ≫ f ≫ (evenPower b n).inv) ≫
      (evenLeft C X conj n).inv
  simp only [whiskerLeft_comp, Category.assoc, ← whisker_exchange_assoc, hom_inv_whiskerRight_assoc]

section

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [DaggerCategory C] {M : Type u} [Category.{v} M] [Preadditive M]
  [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M] {X : M} {conj : M ⥤ C}
  [conj.LeftLinear C] {U : Canon.UnitaryModuleStructure C M}
  {rbar : ∀ c : C, c ⟶ conj.obj (c ⊙ₗ X)} {r : ∀ m : M, m ⟶ conj.obj m ⊙ₗ X}
  {ψ : ∀ n, End (evenObj C X conj n) →ₐ[ℂ] 𝔄} {ψ' : ∀ n, End (evenObj C X conj n ⊙ₗ X) →ₐ[ℂ] 𝔄}
  {A : C} {e : ((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy A} {b : conj.obj X ≅ A}

/-- Through the comparison of `X^(2 n)` with the tensor power of `A ≅ X ⊗ X̄`, the lattice is that
of the internal endomorphism object `A`. -/
theorem IsEvenModel.isPowerModel (h : IsEvenModel L rbar r ψ ψ')
    (hs : IsSolution X conj rbar r L.modulus) (hU : HasDaggers U) (hb : IsComparison e b r)
    (hb' : dagger b.hom = b.inv) : IsPowerModel L U e L.modulus L.modulus
      (fun n => (ψ n).comp (isoConj (evenPower b n)).toAlgHom)
      (fun n => (ψ' n).comp (isoConj ((actionRight C X).mapIso (evenPower b n))).toAlgHom) where
  injective n := (h.injective n).comp (isoConj _).injective
  injective' n := (h.injective' n).comp (isoConj _).injective
  map_dagger n f := by
    rw [hU.dagger_eq]
    exact (congrArg (ψ n) (isoConj_dagger _ (dagger_evenPower_hom hs hU hb' n) f)).trans
      (h.map_dagger n _)
  map_dagger' n f := by
    rw [hU.moduleDagger_eq]
    refine (congrArg (ψ' n) (isoConj_dagger _ ?_ f)).trans (h.map_dagger' n _)
    change dagger ((evenPower b n).hom ⊵ₗ X) = (evenPower b n).inv ⊵ₗ X
    rw [hU.dagger_actionHomLeft, dagger_evenPower_hom hs hU hb']
  map_action n f := by
    refine Eq.trans (congrArg (ψ' n) ?_) (h.map_action n _)
    change (evenPower b n).hom ⊵ₗ X ≫ f ⊵ₗ X ≫ (evenPower b n).inv ⊵ₗ X =
      ((evenPower b n).hom ≫ f ≫ (evenPower b n).inv) ⊵ₗ X
    rw [comp_actionHomLeft, comp_actionHomLeft]
  map_whiskerRight n f := by
    refine Eq.trans (congrArg (ψ (n + 1)) ?_) ((h.map_conj n _).trans (h.map_action n _))
    change (evenPower b (n + 1)).hom ≫ ((tensorPowSuccIso A n).inv ≫ f ▷ A ≫
        (tensorPowSuccIso A n).hom) ≫ (evenPower b (n + 1)).inv =
      conj.map (((evenPower b n).hom ≫ f ≫ (evenPower b n).inv) ⊵ₗ X)
    have h1 := evenPower_succ_comp b n
    have h2 : tensorPow A n ◁ b.hom ≫ (tensorPowSuccIso A n).hom ≫ (evenPower b (n + 1)).inv =
        (evenPower b n).inv ▷ conj.obj X ≫ (conjMul conj (evenObj C X conj n) X).hom := by
      rw [← cancel_epi ((evenPower b n).hom ▷ conj.obj X), hom_inv_whiskerRight_assoc,
        ← cancel_mono (evenPower b (n + 1)).hom, conjMul_comp_evenPower]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h3 := conjMul_naturality_left (conj := conj)
      ((evenPower b n).hom ≫ f ≫ (evenPower b n).inv) X
    rw [Category.assoc, Category.assoc, reassoc_of% h1, Iso.inv_comp_eq, ← h3,
      whisker_exchange_assoc, h2, comp_whiskerRight, comp_whiskerRight, Category.assoc,
      Category.assoc]
  exists_map n f := by
    refine ⟨(evenPower b (n + 1)).inv ≫ conj.map ((evenPower b n).hom ⊵ₗ X ≫ f ≫
      (evenPower b n).inv ⊵ₗ X) ≫ (evenPower b (n + 1)).hom, ?_, ?_⟩
    · refine Eq.trans (congrArg (ψ (n + 1)) ?_) (h.map_conj n _)
      exact (isoConj (evenPower b (n + 1))).apply_symm_apply _
    · have h1 := evenPower_comp_evalLast hs hU hb n
      have h2 : evalLast e n = (evenPower b (n + 1)).inv ⊵ₗ X ≫
          dagger (r (evenObj C X conj n ⊙ₗ X)) ≫ (evenPower b n).hom ⊵ₗ X := by
        rw [← h1, inv_hom_actionHomLeft_assoc]
      rw [comp_actionHomLeft, comp_actionHomLeft, Category.assoc, Category.assoc, h1,
        reassoc_of% (hs.naturality_dagger_r hU ((evenPower b n).hom ⊵ₗ X ≫ f ≫
          (evenPower b n).inv ⊵ₗ X)), h2]
      simp only [Category.assoc, inv_hom_actionHomLeft, Category.comp_id]
  mem_alg_zero n x := by
    refine (h.mem_alg_zero n x).trans ⟨?_, fun ⟨f, hf⟩ => ⟨_, hf⟩⟩
    rintro ⟨f, hf⟩
    obtain ⟨f, rfl⟩ := (isoConj (evenPower b n)).surjective f
    exact ⟨f, hf⟩
  mem_alg_zero' n x := by
    refine (h.mem_alg_zero' n x).trans ⟨?_, fun ⟨f, hf⟩ => ⟨_, hf⟩⟩
    rintro ⟨f, hf⟩
    obtain ⟨f, rfl⟩ := (isoConj ((actionRight C X).mapIso (evenPower b n))).surjective f
    exact ⟨f, hf⟩
  mem_alg_one n f := (h.mem_alg_one n _).trans
    (isoConj_comm_iff b _ (evenPower_comp_mulFirst hs hU hb n) f)
  mem_alg_add_two i n x := by
    refine (h.mem_alg_add_two i n x).trans ⟨?_, ?_⟩
    · rintro ⟨f, hf, hx⟩
      obtain ⟨f, rfl⟩ := (isoConj (evenPower b n)).surjective f
      exact ⟨f, hf, (congrArg (ψ (n + 1)) (isoConj_whiskerLeft b n f)).trans hx⟩
    · rintro ⟨f, hf, hx⟩
      exact ⟨_, hf, (congrArg (ψ (n + 1)) (isoConj_whiskerLeft b n f)).symm.trans hx⟩
  e_odd n := by
    refine (h.e_odd n).trans (congrArg (fun f => (L.modulus : ℂ)⁻¹ • ψ (n + 1) f) ?_)
    have h1 : rbar (evenObj C X conj n) = (evenPower b n).hom ≫
        insertLast e n ≫ (evenPower b (n + 1)).inv := by
      rw [reassoc_of% (evenPower_comp_insertLast hs hU hb n), Iso.hom_inv_id, Category.comp_id]
    change _ = (evenPower b (n + 1)).hom ≫ (U.dagger (insertLast e n) ≫
      insertLast e n) ≫ (evenPower b (n + 1)).inv
    rw [hU.dagger_eq, h1, dagger_comp, dagger_comp, dagger_evenPower_hom hs hU hb',
      dagger_inv_of_dagger_hom _ (dagger_evenPower_hom hs hU hb' (n + 1))]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  e_even n := by
    refine (h.e_even n).trans (congrArg (fun f => (L.modulus : ℂ)⁻¹ • ψ' (n + 1) f) ?_)
    have h1 : dagger (r (evenObj C X conj n ⊙ₗ X)) = (evenPower b (n + 1)).hom ⊵ₗ X ≫
        evalLast e n ≫ (evenPower b n).inv ⊵ₗ X := by
      rw [reassoc_of% (evenPower_comp_evalLast hs hU hb n), hom_inv_actionHomLeft, Category.comp_id]
    have h2 := congrArg dagger h1
    rw [dagger_dagger, dagger_comp, dagger_comp, hU.dagger_actionHomLeft, hU.dagger_actionHomLeft,
      dagger_evenPower_hom hs hU hb' (n + 1),
      dagger_inv_of_dagger_hom _ (dagger_evenPower_hom hs hU hb' n)] at h2
    change _ = (evenPower b (n + 1)).hom ⊵ₗ X ≫ (evalLast e n ≫
      U.moduleDagger (evalLast e n)) ≫ (evenPower b (n + 1)).inv ⊵ₗ X
    rw [hU.moduleDagger_eq, h1, h2]
    simp only [Category.assoc, inv_hom_actionHomLeft_assoc]
  insertLast_comp n := by
    have h1 : insertLast e n = (evenPower b n).inv ≫ rbar (evenObj C X conj n) ≫
        (evenPower b (n + 1)).hom := by
      rw [← evenPower_comp_insertLast hs hU hb n, Iso.inv_hom_id_assoc]
    rw [hU.dagger_eq, h1, dagger_comp, dagger_comp, dagger_evenPower_hom hs hU hb' (n + 1),
      dagger_inv_of_dagger_hom _ (dagger_evenPower_hom hs hU hb' n)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% (hs.rbar_comp_dagger (evenObj C X conj n)), Linear.smul_comp, Category.id_comp,
      Linear.comp_smul, Iso.inv_hom_id]
  comp_evalLast n := by
    have h1 : evalLast e n = (evenPower b (n + 1)).inv ⊵ₗ X ≫
        dagger (r (evenObj C X conj n ⊙ₗ X)) ≫ (evenPower b n).hom ⊵ₗ X := by
      rw [← evenPower_comp_evalLast hs hU hb n, inv_hom_actionHomLeft_assoc]
    rw [hU.moduleDagger_eq, h1, dagger_comp, dagger_comp, hU.dagger_actionHomLeft,
      hU.dagger_actionHomLeft, dagger_evenPower_hom hs hU hb' n,
      dagger_inv_of_dagger_hom _ (dagger_evenPower_hom hs hU hb' (n + 1)), dagger_dagger]
    simp only [Category.assoc, hom_inv_actionHomLeft_assoc]
    rw [reassoc_of% (hs.r_comp_dagger (evenObj C X conj n ⊙ₗ X)), Linear.smul_comp,
      Category.id_comp, Linear.comp_smul, inv_hom_actionHomLeft]
  mul_eq := (pow_two _).symm

end

section

variable {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [DaggerCategory C] {M : Type u} [Category.{v} M] [Preadditive M]
  [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M] [ActionLinear ℂ C M] {X : M}
  {conj : M ⥤ C} [conj.LeftLinear C] {rbar : 𝟭 C ⟶ actionRight C X ⋙ conj}
  {r : 𝟭 M ⟶ conj ⋙ actionRight C X} {U : Canon.UnitaryModuleStructure C M} {A : C}
  {e : ((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy A} {b : conj.obj X ≅ A}

/-- The λ-lattice associated with `(C, M, X)` is the lattice of the triple in the proofs, for every
internal endomorphism object `A` of `X` that a unitary identifies with `X ⊗ X̄`. -/
theorem isLatticeOfTripleVia_of_isAssociated (hU : HasDaggers U)
    (h : L.IsAssociated X conj rbar r) (hb : IsComparison e b fun m => r.app m)
    (hb' : dagger b.hom = b.inv) : (L.toOther h.isStandard).IsLatticeOfTripleVia U e := by
  obtain ⟨ψ, ψ', hψ⟩ := exists_isEvenModel hU h
  exact (hψ.isPowerModel (isSolution h.1 h.id_tensorUnit_ne_zero) hU hb hb').isLatticeOfTripleVia _

/-- The λ-lattice associated with `(C, M, X)` is the lattice of the triple in the proofs, with
`X ⊗ X̄` as internal endomorphism object of `X`. -/
theorem isLatticeOfTriple_of_isAssociated (hU : HasDaggers U)
    (h : L.IsAssociated X conj rbar r) :
    (L.toOther h.isStandard).IsLatticeOfTriple U X (conj.obj X) := by
  have hs := isSolution h.1 h.id_tensorUnit_ne_zero
  refine ⟨endRep hs hU, isLatticeOfTripleVia_of_isAssociated (b := Iso.refl _) hU h ?_ ?_⟩
  · change 𝟙 (conj.obj X) ⊵ₗ X ≫ 𝟙 (conj.obj X) ⊵ₗ X ≫ dagger (r.app X) = dagger (r.app X)
    rw [id_actionHomLeft, Category.id_comp, Category.id_comp]
    rfl
  · exact dagger_id _

end

end Links5
