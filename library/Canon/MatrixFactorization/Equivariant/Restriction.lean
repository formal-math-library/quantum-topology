import Canon.Lemmas.MatrixFactorization.CopyMapHom
import Canon.Lemmas.MatrixFactorization.ProductSpace

/-!
# Restriction of the group to other copies of the Borel subgroup

A map `c` from `ℓ` copies to `ℓ'` copies gives the homomorphism `b ↦ b ∘ c` from `B^ℓ'` to `B^ℓ`,
such as the diagonal `B → B²`.  Along it a space with an action of `B^ℓ` is one with an action of
`B^ℓ'`, and a `B^ℓ`-equivariant factorization is `B^ℓ'`-equivariant.

## Main definitions

* `MatrixFactorization.BorelSpace.restrictGroup`: the space with the action of `B^ℓ'`.
* `MatrixFactorization.EquivariantHomotopyCategory.restrictGroup`: the functor on factorizations.
-/

noncomputable section

open CategoryTheory

namespace MatrixFactorization

variable {n ℓ ℓ' : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- The homomorphism `b ↦ b ∘ c` of the copies of the Borel subgroup, the identity on `G × T_sc`. -/
def copiesHom (G : Type) [Group G] (n : ℕ) (c : Fin ℓ → Fin ℓ') :
    EquivGroup G n ℓ' →* EquivGroup G n ℓ where
  toFun h := (h.1, h.2.1 ∘ c, h.2.2)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem comp_copiesHom_mem (c : Fin ℓ → Fin ℓ') {f : EquivGroup G n ℓ → ℂ}
    (hf : f ∈ equivGroupRing R₀ n ℓ) :
    (fun h => f (copiesHom G n c h)) ∈ equivGroupRing R₀ n ℓ' := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨a, ha, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hx
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩)))
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(c p.1, p.2), rfl⟩)))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨(c p.1, p.2), rfl⟩))
    · exact Algebra.subset_adjoin
        (Or.inr (by rcases hx with rfl | rfl | rfl | rfl <;> simp [copiesHom]))
  | algebraMap a => exact Subalgebra.algebraMap_mem _ a
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

namespace BorelSpace

variable (S : BorelSpace G R₀ n ℓ) (c : Fin ℓ → Fin ℓ')

/-- The same space with the action of `B^ℓ'` through the homomorphism `b ↦ b ∘ c`. -/
abbrev restrictGroup : BorelSpace G R₀ n ℓ' where
  Point := S.Point
  action := MulAction.compHom S.Point (copiesHom G n c)
  ring := S.ring
  regular_inv := S.regular_inv
  regular_smul a ha :=
    prodRing_comp_map (copiesHom G n c) id (fun _ => comp_copiesHom_mem c) (fun _ h => h)
      (S.regular_smul a ha)

/-- The identity, equivariant for the homomorphism `b ↦ b ∘ c`. -/
def restrictionMap : CopyMap (S.restrictGroup c) S where
  toFun := id
  copies := c
  groupPart := MonoidHom.fst _ _
  groupPart_regular a ha := Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩)))
  regular _ h := h
  map_smul _ _ := rfl

variable {S}

/-- The forms on `𝔫^ℓ` restricted to `𝔫^ℓ'`. -/
abbrev restrictForms {W : Type*} [AddCommGroup W] [Module ℂ W] :
    (Finset (Root n ℓ) → S.Point → W) →ₗ[ℂ] Finset (Root n ℓ') → S.Point → W :=
  Forms.reindex (fun a => a.moveTo (c a.copy)) id

end BorelSpace

open BorelSpace

variable {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} (c : Fin ℓ → Fin ℓ')

namespace EquivariantFactorization

variable (X : MixedFactorization S F) {Y Z : MixedFactorization S F}

theorem exists_fixed (w : X.carrier) : ∃ f ∈ regularMaps S.ring X.carrier,
    (∀ (r : Root n ℓ') t, S.mapRep X.rep ((S.restrictionMap c).rootPart r t) f = f) ∧
      ∀ z, f ((S.restrictionMap c).toFun z) = w :=
  ⟨fun _ => w, const_mem_regularMaps w, fun _ _ => map_one (S.mapRep X.rep) ▸ rfl, fun _ => rfl⟩

/-- The factorization with the group restricted along `b ↦ b ∘ c`. -/
def restrictGroupObj : MixedFactorization (S.restrictGroup c) F where
  carrier := X.carrier
  rep := X.rep.comp (copiesHom G n c)
  rational := (S.restrictionMap c).isRationalRep_pullRep X.rational
  sign := X.sign
  sign_sign := X.sign_sign
  sign_rep _ := X.sign_rep _
  diff := restrictForms c X.diff
  homogeneous := (S.restrictionMap c).isHomogeneous_pull X.homogeneous
  filtered := ((S.restrictionMap c).pullbackObj X (X.exists_fixed c)).filtered
  total_total := ((S.restrictionMap c).pullbackObj X (X.exists_fixed c)).total_total

variable {X}

/-- The map with the group restricted. -/
def restrictGroupMap (f : X ⟶ Y) : X.restrictGroupObj c ⟶ Y.restrictGroupObj c where
  field := restrictForms c f.field
  homogeneous := (S.restrictionMap c).isHomogeneous_pull f.homogeneous
  comm := ((S.restrictionMap c).pullbackHom (X.exists_fixed c) (Y.exists_fixed c) f).comm

/-- The restriction of the group, as a functor. -/
def restrictGroup :
    MixedFactorization S F ⥤ MixedFactorization (S.restrictGroup c) F where
  obj X := X.restrictGroupObj c
  map := restrictGroupMap c
  map_id _ := Hom.ext (Forms.reindex_single_empty _ _ _)
  map_comp f g := Hom.ext (Forms.reindex_mul _ _ _ _ g.field f.field)

theorem totalOp_restrictForms {m : Finset (Root n ℓ) → S.Point → X.carrier}
    (hm : m ∈ S.cochains X.carrier) :
    (S.restrictGroup c).totalOp (X.rep.comp (copiesHom G n c)) X.sign (restrictForms c X.diff)
      (restrictForms c m) = restrictForms c (X.total m) :=
  (S.restrictionMap c).totalOp_pull X ((S.restrictionMap c).isRationalRep_pullRep X.rational)
    (fun _ _ _ => rfl) rfl hm fun _ _ _ => map_one (S.mapRep X.rep) ▸ rfl

theorem act_restrictForms (k : S.Field X.carrier Y.carrier)
    (m : Finset (Root n ℓ) → S.Point → X.carrier) :
    (S.restrictGroup c).act X.sign Y.sign (restrictForms c k) (restrictForms c m) =
      restrictForms c (S.act X.sign Y.sign k m) :=
  (S.restrictionMap c).act_pull rfl k m

/-- Homotopic maps are homotopic with the group restricted. -/
theorem homotopic_restrictGroupMap {f g : X ⟶ Y} (h : homotopic f g) :
    homotopic (restrictGroupMap c f) (restrictGroupMap c g) := by
  obtain ⟨k, hk, e⟩ := h
  have hk' := (S.restrictionMap c).isHomogeneous_pull hk
  have hfg := f.homogeneous.add g.homogeneous.neg
  rw [← sub_eq_add_neg] at hfg
  refine ⟨restrictForms c k, hk', fun m hm => ?_⟩
  have hsub : (restrictGroupMap c f).field - (restrictGroupMap c g).field =
      restrictForms c (f.field - g.field) := (map_sub (restrictForms c) f.field g.field).symm
  rw [hsub]
  refine homotopy_of_const (X.restrictGroupObj c).rational (Y.restrictGroupObj c).rational
    X.sign_sign Y.sign_sign ((S.restrictionMap c).isHomogeneous_pull hfg).parity hk'.regular
    hk'.parity (X.restrictGroupObj c).homogeneous.parity (Y.restrictGroupObj c).homogeneous.parity
    (fun (v : X.carrier) => ?_) m hm
  have hv := const_mem_cochains (S := S) v
  have key := congrArg (restrictForms c) (e _ hv)
  rw [map_add, ← totalOp_restrictForms c (act_mem_cochains hk.regular hv), ← act_restrictForms,
    ← act_restrictForms, ← act_restrictForms, ← totalOp_restrictForms c hv,
    Forms.reindex_single_empty] at key
  exact key

end EquivariantFactorization

/-- The restriction of the group from `B^ℓ` to `B^ℓ'` along the homomorphism `b ↦ b ∘ c`, such as
the diagonal `B → B²`, on the homotopy categories of factorizations.  The representation and the
differential stay; the corrections, which are forms on `𝔫^ℓ`, are restricted to `𝔫^ℓ'`.

See more: standard notion (restriction of the acting group along a homomorphism) -/
def EquivariantHomotopyCategory.restrictGroup :
    LargeHomotopyCategory S F (split := false) ⥤
      LargeHomotopyCategory (S.restrictGroup c) F (split := false) :=
  CategoryTheory.Quotient.lift _
    (EquivariantFactorization.restrictGroup c ⋙ CategoryTheory.Quotient.functor _)
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _
      (EquivariantFactorization.homotopic_restrictGroupMap c h)

end MatrixFactorization
