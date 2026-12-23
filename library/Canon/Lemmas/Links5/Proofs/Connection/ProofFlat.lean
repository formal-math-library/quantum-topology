import Canon.Lemmas.Links5.Connection.InducedStructure
import Canon.Lemmas.SmallIndexSubfactors.Foundations.FlatWhisker

/-!
# The category of connections of the proofs in terms of flat fields

The morphisms of this category are matrices over a string algebra. They all come from flat fields,
and the composites, the tensor products with identities, the associator and the unitors are given by
matrices of complex numbers.

## Main definitions

* `Links5.ofField`: the morphism of a flat field.
* `Links5.oneField`, `Links5.mulField`: the identity and the composites of flat fields.
* `Links5.relabelMat`: the matrix of a bijection between vertical edges.
* `Links5.assocEdge`, `Links5.unitLeftEdge`, `Links5.unitRightEdge`

## Main results

* `Links5.exists_ofField`: every morphism is that of a flat field.
* `Links5.ofField_comp`, `Links5.whiskerLeft_ofField`, `Links5.ofField_whiskerRight`
* `Links5.associator_eq_ofField`, `Links5.leftUnitor_eq_ofField`, `Links5.rightUnitor_eq_ofField`
-/

open CategoryTheory MonoidalCategory Matrix
open Subfactor Subfactor.Connection

noncomputable section

namespace Links5

variable {K : StringGraph} {γ γ' γ'' δ δ' : Subfactor.Connection K K}

/-- The unit field of a connection. -/
def oneField (γ : Subfactor.Connection K K) : Flat γ γ :=
  ⟨1, fun _ _ h => Matrix.one_apply_ne fun h' => h (h' ▸ ⟨rfl, rfl⟩), by
    rw [Matrix.one_mul, Matrix.mul_one]⟩

/-- The composite of two flat fields. -/
def mulField (c : Flat γ γ') (d : Flat γ' γ'') : Flat γ γ'' :=
  ⟨d.1 * c.1, fun g e h => by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun f _ => ?_
    by_cases h1 : γ'.s f = γ.s e ∧ γ'.t f = γ.t e
    · rw [d.2.1 g f fun h2 => h ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩, zero_mul]
    · rw [c.2.1 f e h1, mul_zero], by
    rw [Matrix.mul_assoc, c.2.2, ← Matrix.mul_assoc, d.2.2, Matrix.mul_assoc]⟩

theorem tensorMatHom_mul_apply (γ δ : Subfactor.Connection K K) {J : Type}
    (A : Matrix (γ.E × δ.E) J K.Alg) (p : (γ.comp δ).E) (j : J) :
    (tensorMatHom γ δ * A) p j = K.vertexProj (δ.t p.1.2) * A p.1 j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single p.1]
  · exact congrArg (· * _) (if_pos rfl)
  · exact fun q _ h => mul_eq_zero_of_left (if_neg h.symm) _
  · exact fun h => absurd (Finset.mem_univ _) h

theorem mul_tensorMatHom_apply (γ δ : Subfactor.Connection K K) {J : Type}
    (A : Matrix J (γ.comp δ).E K.Alg) (j : J) (q : γ.E × δ.E) :
    (A * tensorMatHom γ δ) j q =
      if h : γ.t q.1 = δ.s q.2 then A j ⟨q, h⟩ * K.vertexProj (δ.t q.2) else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨q, h⟩]
    · exact congrArg (_ * ·) (if_pos rfl)
    · exact fun p _ hp => mul_eq_zero_of_right _ (if_neg fun h' => hp (Subtype.ext h'))
    · exact fun h => absurd (Finset.mem_univ _) h
  · exact Finset.sum_eq_zero fun p _ => mul_eq_zero_of_right _
      (if_neg fun h' : p.1 = q => h (h' ▸ p.2))

theorem whiskerLeft_tensorIso (γ : Subfactor.Connection K K) (c : Flat δ δ') :
    γ.toSect ◁ flatHom δ δ' c ≫ (tensorIso γ δ').hom =
      (tensorIso γ δ).hom ≫ flatHom _ _ (SmallIndexSubfactors.flatWhiskerLeft γ δ δ' c) := by
  refine Sect.hom_ext (Matrix.ext fun (p : (γ.comp δ').E) (q : γ.E × δ.E) => ?_)
  refine (tensorMatHom_mul_apply γ δ' _ p q).trans
    (Eq.trans ?_ (mul_tensorMatHom_apply γ δ _ p q).symm)
  show K.vertexProj (δ'.t p.1.2) * (δ'.sector (γ.sector 1 p.1.1 q.1) * flatMat δ δ' c.1) p.1.2 q.2 =
    if h : γ.t q.1 = δ.s q.2 then (if p.1.1 = q.1 then c.1 p.1.2 q.2 else 0) •
      K.vertexProj (δ.t q.2) * K.vertexProj (δ.t q.2) else 0
  rw [sector_one, Matrix.diagonal_apply]
  obtain ⟨⟨e, f⟩, hp⟩ := p
  obtain ⟨e', f'⟩ := q
  by_cases h1 : e = e'
  · subst h1
    rw [if_pos rfl, if_pos rfl, sector_vertexProj, Matrix.diagonal_mul, if_pos hp.symm,
      flatMat_apply]
    by_cases h2 : δ'.s f = δ.s f' ∧ δ'.t f = δ.t f'
    · rw [dif_pos (hp.trans h2.1), h2.2, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
        StringGraph.vertexProj_mul_vertexProj, if_pos rfl, StringGraph.vertexProj_mul_vertexProj,
        if_pos rfl]
    · rw [c.2.1 f f' h2, zero_smul, mul_zero, mul_zero, zero_mul]
      split_ifs <;> rfl
  · rw [if_neg h1, if_neg h1, map_zero, Matrix.zero_mul, Matrix.zero_apply, mul_zero, zero_smul,
      zero_mul]
    split_ifs <;> rfl

/-- The product of a flat field with the unit field of a connection is flat. -/
theorem flat_whiskerRight_mem {c : Matrix γ'.E γ.E ℂ} (hc : c ∈ Flat γ γ')
    (δ : Subfactor.Connection K K) :
    (Matrix.of fun (f : (γ'.comp δ).E) (e : (γ.comp δ).E) =>
      if f.1.2 = e.1.2 then c f.1.1 e.1.1 else 0) ∈ Flat (γ.comp δ) (γ'.comp δ) := by
  refine ⟨fun f e h => ?_, ?_⟩
  · rw [Matrix.of_apply]
    split_ifs with h1
    · refine hc.1 _ _ fun h2 => h ⟨h2.1, ?_⟩
      change δ.t f.1.2 = δ.t e.1.2
      rw [h1]
    · rfl
  · ext f e'
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.of_apply]
    have hL : ∑ e : (γ.comp δ).E, (if f.1.2 = e.1.2 then c f.1.1 e.1.1 else 0) *
        (γ.comp δ).W e e' = (∑ e₁, c f.1.1 e₁ * γ.W e₁ e'.1.1) * δ.W f.1.2 e'.1.2 := by
      refine (sum_composable γ δ fun e₁ e₂ => (if f.1.2 = e₂ then c f.1.1 e₁ else 0) *
        (γ.W e₁ e'.1.1 * δ.W e₂ e'.1.2)).trans ?_
      rw [Finset.sum_comm, Finset.sum_eq_single f.1.2, Finset.sum_mul]
      · refine Finset.sum_congr rfl fun e₁ _ => ?_
        rw [if_pos rfl]
        split_ifs with h
        · ring
        · rw [hc.1 _ _ fun h2 => h (h2.2.symm.trans f.2), zero_mul, zero_mul]
      · intro e₂ _ he
        exact Finset.sum_eq_zero fun e₁ _ => by rw [if_neg (Ne.symm he), zero_mul, ite_self]
      · exact fun h => absurd (Finset.mem_univ _) h
    have hR : ∑ f' : (γ'.comp δ).E, (γ'.comp δ).W f f' *
        (if f'.1.2 = e'.1.2 then c f'.1.1 e'.1.1 else 0) =
        (∑ f₁, γ'.W f.1.1 f₁ * c f₁ e'.1.1) * δ.W f.1.2 e'.1.2 := by
      refine (sum_composable γ' δ fun f₁ f₂ => (γ'.W f.1.1 f₁ * δ.W f.1.2 f₂) *
        (if f₂ = e'.1.2 then c f₁ e'.1.1 else 0)).trans ?_
      rw [Finset.sum_comm, Finset.sum_eq_single e'.1.2, Finset.sum_mul]
      · refine Finset.sum_congr rfl fun f₁ _ => ?_
        rw [if_pos rfl]
        split_ifs with h
        · ring
        · rw [hc.1 _ _ fun h2 => h (h2.2.trans e'.2), mul_zero, zero_mul]
      · intro f₂ _ hf
        exact Finset.sum_eq_zero fun f₁ _ => by rw [if_neg hf, mul_zero, ite_self]
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [hL, hR, Flat.sum_mul_W hc]

theorem whiskerRight_tensorIso (c : Flat γ γ') (δ : Subfactor.Connection K K) :
    flatHom γ γ' c ▷ δ.toSect ≫ (tensorIso γ' δ).hom =
      (tensorIso γ δ).hom ≫ flatHom _ _ ⟨_, flat_whiskerRight_mem c.2 δ⟩ := by
  refine Sect.hom_ext (Matrix.ext fun (p : (γ'.comp δ).E) (q : γ.E × δ.E) => ?_)
  refine (tensorMatHom_mul_apply γ' δ _ p q).trans
    (Eq.trans ?_ (mul_tensorMatHom_apply γ δ _ p q).symm)
  have h0 : (flatHom γ γ' c ▷ δ.toSect).mat p.1 q =
      (δ.sector (c.1 p.1.1 q.1 • K.vertexProj (γ.t q.1))) p.1.2 q.2 :=
    Sect.whiskerRight_mat (flatHom γ γ' c) δ.toSect p.1 q
  refine (congrArg (K.vertexProj (δ.t p.1.2) * ·) h0).trans ?_
  show K.vertexProj (δ.t p.1.2) * δ.sector (c.1 p.1.1 q.1 • K.vertexProj (γ.t q.1)) p.1.2 q.2 =
    if h : γ.t q.1 = δ.s q.2 then (if p.1.2 = q.2 then c.1 p.1.1 q.1 else 0) •
      K.vertexProj (δ.t q.2) * K.vertexProj (δ.t q.2) else 0
  obtain ⟨⟨e, f⟩, hp⟩ := p
  obtain ⟨e', f'⟩ := q
  have h3 : δ.sector (c.1 e e' • K.vertexProj (γ.t e')) f f' =
      c.1 e e' • δ.sector (K.vertexProj (γ.t e')) f f' :=
    congrFun (congrFun (δ.sector.map_smul' (c.1 e e') (K.vertexProj (γ.t e'))) f) f'
  rw [h3, sector_vertexProj, Matrix.diagonal_apply]
  by_cases h1 : f = f'
  · subst h1
    rw [if_pos rfl, if_pos rfl]
    by_cases h2 : γ.t e' = δ.s f
    · rw [if_pos h2.symm, dif_pos h2, mul_smul_comm, smul_mul_assoc]
    · rw [if_neg fun h => h2 h.symm, dif_neg h2, smul_zero, mul_zero]
  · rw [if_neg h1, if_neg h1, smul_zero, mul_zero, zero_smul, zero_mul]
    split_ifs <;> rfl

/-! ### Connections that differ by a bijection of the vertical edges -/

/-- The matrix of a bijection between the vertical edges of two connections. -/
def relabelMat (σ : γ.E ≃ γ'.E) : Matrix γ'.E γ.E ℂ :=
  Matrix.of fun f e => if σ e = f then 1 else 0

theorem relabelMat_mem {σ : γ.E ≃ γ'.E} (hs : ∀ e, γ'.s (σ e) = γ.s e)
    (ht : ∀ e, γ'.t (σ e) = γ.t e) (hW : ∀ e e', γ'.W (σ e) (σ e') = γ.W e e') :
    relabelMat σ ∈ Flat γ γ' := by
  refine ⟨fun f e h => if_neg fun h' => h ?_, ?_⟩
  · rw [← h', hs, ht]
    exact ⟨rfl, rfl⟩
  · ext f e
    obtain ⟨f, rfl⟩ := σ.surjective f
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [relabelMat, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      σ.injective.eq_iff, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, hW]

theorem flatMat_relabelMat_mul {σ : γ.E ≃ γ'.E} {J : Type} (A : Matrix γ.E J K.Alg) (e : γ.E)
    (j : J) : (flatMat γ γ' (relabelMat σ) * A) (σ e) j = K.vertexProj (γ.t e) * A e j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single e]
  · rw [flatMat_apply, relabelMat, Matrix.of_apply, if_pos rfl, one_smul]
  · intro e' _ h
    rw [flatMat_apply, relabelMat, Matrix.of_apply, if_neg fun h' => h (σ.injective h'), zero_smul,
      zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem comp_relabelMat_mat {σ : γ.E ≃ γ'.E} (hσ : relabelMat σ ∈ Flat γ γ') {X : Sect ℂ K.Alg}
    (f : X ⟶ γ.toSect) (e : γ.E) (j : X.J) :
    (f ≫ flatHom γ γ' ⟨_, hσ⟩).mat (σ e) j = f.mat e j := by
  refine (flatMat_relabelMat_mul f.mat e j).trans (Eq.trans ?_ (congrFun (congrFun f.one_mul e) j))
  exact ((congrArg (fun A : Matrix γ.toSect.J γ.toSect.J K.Alg => (A * f.mat) e j)
    γ.sector_one).trans (Matrix.diagonal_mul _ _ _ _)).symm

theorem comp_tensorIso_mat {X : Sect ℂ K.Alg} (f : X ⟶ γ.toSect ⊗ δ.toSect) (p : (γ.comp δ).E)
    (j : X.J) : (f ≫ (tensorIso γ δ).hom).mat p j = f.mat p.1 j := by
  refine (tensorMatHom_mul_apply γ δ f.mat p j).trans
    (Eq.trans ?_ (congrFun (congrFun f.one_mul p.1) j))
  refine ((Matrix.mul_apply (M := sectorPair γ δ 1) (N := f.mat)).trans
    ((Finset.sum_eq_single p.1 (fun q _ h => ?_)
      fun h => absurd (Finset.mem_univ _) h).trans ?_)).symm
  · rw [sectorPair_one_apply, if_neg fun h' => h h'.1.symm, zero_mul]
  · rw [sectorPair_one_apply, if_pos ⟨rfl, p.2⟩]

/-- The two ways to take three vertical edges together. -/
def assocEdge (γ δ ε : Subfactor.Connection K K) :
    ((γ.comp δ).comp ε).E ≃ (γ.comp (δ.comp ε)).E where
  toFun p := ⟨(p.1.1.1.1, ⟨(p.1.1.1.2, p.1.2), p.2⟩), p.1.1.2⟩
  invFun p := ⟨(⟨(p.1.1, p.1.2.1.1), p.2⟩, p.1.2.1.2), p.1.2.2⟩

theorem assocEdge_mem (γ δ ε : Subfactor.Connection K K) :
    relabelMat (assocEdge γ δ ε) ∈ Flat ((γ.comp δ).comp ε) (γ.comp (δ.comp ε)) :=
  relabelMat_mem (fun _ => rfl) (fun _ => rfl) fun _ _ => (mul_assoc _ _ _).symm

theorem associator_tensorIso (γ δ ε : Subfactor.Connection K K) :
    (α_ γ.toSect δ.toSect ε.toSect).hom ≫ γ.toSect ◁ (tensorIso δ ε).hom ≫
        (tensorIso γ (δ.comp ε)).hom =
      (tensorIso γ δ).hom ▷ ε.toSect ≫ (tensorIso (γ.comp δ) ε).hom ≫
        flatHom _ _ ⟨_, assocEdge_mem γ δ ε⟩ := by
  have h2 : ∀ (p : ((γ.comp δ).comp ε).E) (q : (γ.E × δ.E) × ε.E),
      ((tensorIso γ δ).hom ▷ ε.toSect ≫ (tensorIso (γ.comp δ) ε).hom ≫
        flatHom _ _ ⟨_, assocEdge_mem γ δ ε⟩).mat (assocEdge γ δ ε p) q =
          ((tensorIso γ δ).hom ▷ ε.toSect).mat p.1 q := fun p q =>
    (congrArg (fun T : (γ.toSect ⊗ δ.toSect) ⊗ ε.toSect ⟶ (γ.comp (δ.comp ε)).toSect =>
      T.mat (assocEdge γ δ ε p) q) (Category.assoc _ _ _).symm).trans <|
    (comp_relabelMat_mat (assocEdge_mem γ δ ε)
      ((tensorIso γ δ).hom ▷ ε.toSect ≫ (tensorIso (γ.comp δ) ε).hom) p q).trans
        (comp_tensorIso_mat ((tensorIso γ δ).hom ▷ ε.toSect) p q)
  have h1 : ∀ (p : ((γ.comp δ).comp ε).E) (q : (γ.E × δ.E) × ε.E),
      ((α_ γ.toSect δ.toSect ε.toSect).hom ≫ γ.toSect ◁ (tensorIso δ ε).hom ≫
        (tensorIso γ (δ.comp ε)).hom).mat (assocEdge γ δ ε p) q =
          (γ.toSect ◁ (tensorIso δ ε).hom).mat (assocEdge γ δ ε p).1 (q.1.1, (q.1.2, q.2)) :=
    fun p q => (congrFun (congrFun (Sect.mat_comp_of_isReindex
      (Sect.isReindex_associator_hom γ.toSect δ.toSect ε.toSect)
        (γ.toSect ◁ (tensorIso δ ε).hom ≫ (tensorIso γ (δ.comp ε)).hom))
          (assocEdge γ δ ε p)) q).trans
      (comp_tensorIso_mat (γ.toSect ◁ (tensorIso δ ε).hom) (assocEdge γ δ ε p)
        (q.1.1, (q.1.2, q.2)))
  have h3 : ∀ (p : ((γ.comp δ).comp ε).E) (q : (γ.E × δ.E) × ε.E),
      (γ.toSect ◁ (tensorIso δ ε).hom).mat (assocEdge γ δ ε p).1 (q.1.1, (q.1.2, q.2)) =
        ((tensorIso γ δ).hom ▷ ε.toSect).mat p.1 q := fun p q => by
    have h4 : (γ.toSect ◁ (tensorIso δ ε).hom).mat (assocEdge γ δ ε p).1 (q.1.1, (q.1.2, q.2)) =
        ((δ.comp ε).sector (γ.sector 1 p.1.1.1.1 q.1.1) * tensorMatHom δ ε)
          ⟨(p.1.1.1.2, p.1.2), p.2⟩ (q.1.2, q.2) :=
      Sect.whiskerLeft_mat γ.toSect (tensorIso δ ε).hom _ _
    have h5 : ((tensorIso γ δ).hom ▷ ε.toSect).mat p.1 q =
        ε.sector (tensorMatHom γ δ p.1.1 q.1) p.1.2 q.2 :=
      Sect.whiskerRight_mat (tensorIso γ δ).hom ε.toSect _ _
    rw [h4, h5]
    obtain ⟨⟨⟨⟨e, f⟩, hp⟩, g⟩, hp'⟩ := p
    obtain ⟨⟨a, b⟩, c⟩ := q
    show ((δ.comp ε).sector (γ.sector 1 e a) * tensorMatHom δ ε) ⟨(f, g), hp'⟩ (b, c) =
      ε.sector (if (e, f) = (a, b) then K.vertexProj (δ.t b) else 0) g c
    rw [sector_one, Matrix.diagonal_apply]
    by_cases h6 : e = a
    · subst h6
      rw [if_pos rfl, sector_vertexProj, Matrix.diagonal_mul, if_pos hp.symm]
      show K.vertexProj (ε.t g) * (if (f, g) = (b, c) then K.vertexProj (ε.t c) else 0) = _
      by_cases h7 : f = b
      · subst h7
        rw [if_pos rfl, sector_vertexProj, Matrix.diagonal_apply, if_pos hp'.symm]
        by_cases h8 : g = c
        · subst h8
          rw [if_pos rfl, if_pos rfl, StringGraph.vertexProj_mul_vertexProj, if_pos rfl]
        · rw [if_neg h8, if_neg fun h => h8 (congrArg Prod.snd h), mul_zero]
      · rw [if_neg fun h => h7 (congrArg Prod.fst h), if_neg fun h => h7 (congrArg Prod.snd h),
          mul_zero, map_zero, Matrix.zero_apply]
    · rw [if_neg h6, if_neg fun h => h6 (congrArg Prod.fst h), map_zero, map_zero, Matrix.zero_mul,
        Matrix.zero_apply, Matrix.zero_apply]
  refine Sect.hom_ext (Matrix.ext fun (p : (γ.comp (δ.comp ε)).E) (q : (γ.E × δ.E) × ε.E) => ?_)
  obtain ⟨p, rfl⟩ := (assocEdge γ δ ε).surjective p
  exact (h1 p q).trans ((h3 p q).trans (h2 p q).symm)

/-- A trivial vertical edge above a vertical edge may be left out. -/
def unitLeftEdge (γ : Subfactor.Connection K K) : ((one K).comp γ).E ≃ γ.E where
  toFun p := p.1.2
  invFun e := ⟨(γ.s e, e), rfl⟩
  left_inv p := Subtype.ext (Prod.ext p.2.symm rfl)

theorem unitLeftEdge_mem (γ : Subfactor.Connection K K) :
    relabelMat (unitLeftEdge γ) ∈ Flat ((one K).comp γ) γ := by
  refine relabelMat_mem (fun p => p.2.symm) (fun _ => rfl) fun p q => ?_
  obtain ⟨e, rfl⟩ := (unitLeftEdge γ).symm.surjective p
  obtain ⟨e', rfl⟩ := (unitLeftEdge γ).symm.surjective q
  show γ.W e e' = (if K.adj (γ.s e) (γ.s e') then 1 else 0) * γ.W e e'
  split_ifs with h
  · rw [one_mul]
  · rw [γ.W_eq_zero e e' fun h' => h h'.1, mul_zero]

theorem leftUnitor_tensorIso (γ : Subfactor.Connection K K) :
    (unitIso K).hom ▷ γ.toSect ≫ (tensorIso (one K) γ).hom ≫ flatHom _ _ ⟨_, unitLeftEdge_mem γ⟩ =
      (λ_ γ.toSect).hom := by
  refine Sect.hom_ext (Matrix.ext fun (e : γ.E) (q : Unit × γ.E) => ?_)
  obtain ⟨p, rfl⟩ := (unitLeftEdge γ).surjective e
  have h1 : ((unitIso K).hom ▷ γ.toSect ≫ (tensorIso (one K) γ).hom ≫
      flatHom _ _ ⟨_, unitLeftEdge_mem γ⟩).mat (unitLeftEdge γ p) q =
        ((unitIso K).hom ▷ γ.toSect).mat p.1 q :=
    (congrArg (fun T : 𝟙_ (Sect ℂ K.Alg) ⊗ γ.toSect ⟶ γ.toSect => T.mat (unitLeftEdge γ p) q)
      (Category.assoc _ _ _).symm).trans <|
    (comp_relabelMat_mat (unitLeftEdge_mem γ)
      ((unitIso K).hom ▷ γ.toSect ≫ (tensorIso (one K) γ).hom) p q).trans
        (comp_tensorIso_mat ((unitIso K).hom ▷ γ.toSect) p q)
  have h2 : ((unitIso K).hom ▷ γ.toSect).mat p.1 q = γ.sector (K.vertexProj p.1.1) p.1.2 q.2 :=
    Sect.whiskerRight_mat (unitIso K).hom γ.toSect _ _
  have h3 : (λ_ γ.toSect).hom.mat (unitLeftEdge γ p) q = γ.sector 1 p.1.2 q.2 := rfl
  refine h1.trans (h2.trans (Eq.trans ?_ h3.symm))
  have h4 : γ.s p.1.2 = p.1.1 := p.2.symm
  rw [sector_vertexProj, sector_one, Matrix.diagonal_apply, Matrix.diagonal_apply, if_pos h4]

/-- A trivial vertical edge below a vertical edge may be left out. -/
def unitRightEdge (γ : Subfactor.Connection K K) : (γ.comp (one K)).E ≃ γ.E where
  toFun p := p.1.1
  invFun e := ⟨(e, γ.t e), rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl p.2)

theorem unitRightEdge_mem (γ : Subfactor.Connection K K) :
    relabelMat (unitRightEdge γ) ∈ Flat (γ.comp (one K)) γ := by
  refine relabelMat_mem (fun _ => rfl) (fun p => p.2) fun p q => ?_
  obtain ⟨e, rfl⟩ := (unitRightEdge γ).symm.surjective p
  obtain ⟨e', rfl⟩ := (unitRightEdge γ).symm.surjective q
  show γ.W e e' = γ.W e e' * (if K.adj (γ.t e) (γ.t e') then 1 else 0)
  split_ifs with h
  · rw [mul_one]
  · rw [γ.W_eq_zero e e' fun h' => h h'.2, zero_mul]

theorem rightUnitor_tensorIso (γ : Subfactor.Connection K K) :
    γ.toSect ◁ (unitIso K).hom ≫ (tensorIso γ (one K)).hom ≫ flatHom _ _ ⟨_, unitRightEdge_mem γ⟩ =
      (ρ_ γ.toSect).hom := by
  refine Sect.hom_ext (Matrix.ext fun (e : γ.E) (q : γ.E × Unit) => ?_)
  obtain ⟨p, rfl⟩ := (unitRightEdge γ).surjective e
  have h1 : (γ.toSect ◁ (unitIso K).hom ≫ (tensorIso γ (one K)).hom ≫
      flatHom _ _ ⟨_, unitRightEdge_mem γ⟩).mat (unitRightEdge γ p) q =
        (γ.toSect ◁ (unitIso K).hom).mat p.1 q :=
    (congrArg (fun T : γ.toSect ⊗ 𝟙_ (Sect ℂ K.Alg) ⟶ γ.toSect => T.mat (unitRightEdge γ p) q)
      (Category.assoc _ _ _).symm).trans <|
    (comp_relabelMat_mat (unitRightEdge_mem γ)
      (γ.toSect ◁ (unitIso K).hom ≫ (tensorIso γ (one K)).hom) p q).trans
        (comp_tensorIso_mat (γ.toSect ◁ (unitIso K).hom) p q)
  have h2 : (γ.toSect ◁ (unitIso K).hom).mat p.1 q =
      ((one K).sector (γ.sector 1 p.1.1 q.1) * unitMatHom K) p.1.2 q.2 :=
    Sect.whiskerLeft_mat γ.toSect (unitIso K).hom _ _
  have h3 : (ρ_ γ.toSect).hom.mat (unitRightEdge γ p) q = γ.sector 1 p.1.1 q.1 := rfl
  refine h1.trans (h2.trans (Eq.trans ?_ h3.symm))
  have h4 : p.1.2 = γ.t p.1.1 := p.2.symm
  rw [sector_one, Matrix.diagonal_apply]
  split_ifs with h
  · rw [sector_vertexProj, Matrix.diagonal_mul]
    refine (congrArg (· * K.vertexProj p.1.2) (if_pos h4)).trans ?_
    show K.vertexProj p.1.2 * K.vertexProj p.1.2 = K.vertexProj (γ.t p.1.1)
    rw [StringGraph.vertexProj_mul_vertexProj, if_pos rfl, h4]
  · rw [map_zero, Matrix.zero_mul, Matrix.zero_apply]

/-! ### The monoidal category -/

section Category

variable {γ δ ε : ConnCat K}

/-- The morphism of a flat field. -/
def ofField (c : Flat (K := K) (L := K) γ δ) : γ ⟶ δ := InducedCategory.homMk (flatHom γ δ c)

theorem ofField_oneField (γ : ConnCat K) : ofField (oneField (K := K) γ) = 𝟙 γ :=
  InducedCategory.hom_ext (Sect.hom_ext (flatMat_one (K := K) (L := K) γ))

theorem ofField_comp (c : Flat (K := K) (L := K) γ δ) (d : Flat (K := K) (L := K) δ ε) :
    ofField c ≫ ofField d = ofField (mulField c d) :=
  InducedCategory.hom_ext (Sect.hom_ext (flatMat_mul c.2).symm)

/-- Every morphism is that of a flat field. -/
theorem exists_ofField (f : γ ⟶ δ) : ∃ c, ofField c = f :=
  let ⟨c, hc⟩ := flatHom_surjective (K := K) γ δ f.hom
  ⟨c, InducedCategory.hom_ext hc⟩

theorem whiskerLeft_ofField (γ : ConnCat K) (c : Flat (K := K) (L := K) δ ε) :
    γ ◁ ofField c = ofField (SmallIndexSubfactors.flatWhiskerLeft (K := K) (L := K) γ δ ε c) :=
  InducedCategory.hom_ext <| (Iso.inv_comp_eq (tensorIso γ δ)).2 (whiskerLeft_tensorIso γ c)

theorem ofField_whiskerRight (c : Flat (K := K) (L := K) γ δ) (ε : ConnCat K) :
    ofField c ▷ ε = ofField ⟨_, flat_whiskerRight_mem c.2 ε⟩ :=
  InducedCategory.hom_ext <| (Iso.inv_comp_eq (tensorIso γ ε)).2 (whiskerRight_tensorIso c ε)

theorem associator_eq_ofField (γ δ ε : ConnCat K) :
    (α_ γ δ ε).hom = ofField ⟨_, assocEdge_mem γ δ ε⟩ :=
  InducedCategory.hom_ext <| associator_eq_of (tensorIso γ δ) (tensorIso δ ε)
    (tensorIso (Connection.comp (K := K) γ δ) ε) (tensorIso γ (Connection.comp (K := K) δ ε))
    (associator_tensorIso γ δ ε)

theorem leftUnitor_eq_ofField (γ : ConnCat K) : (λ_ γ).hom = ofField ⟨_, unitLeftEdge_mem γ⟩ :=
  InducedCategory.hom_ext <| leftUnitor_eq_of (unitIso K) (tensorIso (one K) γ)
    (leftUnitor_tensorIso γ)

theorem rightUnitor_eq_ofField (γ : ConnCat K) : (ρ_ γ).hom = ofField ⟨_, unitRightEdge_mem γ⟩ :=
  InducedCategory.hom_ext <| rightUnitor_eq_of (unitIso K) (tensorIso γ (one K))
    (rightUnitor_tensorIso γ)

end Category

end Links5
