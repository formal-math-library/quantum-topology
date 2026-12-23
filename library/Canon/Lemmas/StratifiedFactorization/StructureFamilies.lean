import Canon.Lemmas.StratifiedFactorization.BasicValues

/-!
# The fibres of `Mfld(B)` over singular manifolds

Let `X` be a singular manifold.  The families of `B`-structures on `X` over a simplicial set `N` are
the maps over `Bsc` to `B` from the product of `N` with the basics over `X`.

## Main definitions and results

* `BManifold.basicsOver.ofProd`, `BManifold.basicsOver.toProd`: the basics over a constant map.
* `BManifold.fibreValue`: the values of a family of structures.
* `BManifold.exists_fibreValue_eq`, `BManifold.fibreValue_injective`: they determine the family.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics} {A A' K N N' : SSet.{1}}

namespace basicsOver

section Components

variable {σ : A ⟶ snglrNerve}

/-- A map to the basics over `σ` is determined by its three components. -/
theorem hom_ext {f g : K ⟶ basicsOver σ} (h₁ : f ≫ toBsc σ = g ≫ toBsc σ)
    (h₂ : f ≫ base σ = g ≫ base σ) (h₃ : f ▷ Δ[1] ≫ homotopy σ = g ▷ Δ[1] ≫ homotopy σ) :
    f = g := by
  apply NatTrans.ext
  funext m
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  refine ext' (ConcreteCategory.congr_hom (congr_app h₁ m) x)
    (ConcreteCategory.congr_hom (congr_app h₂ m) x) fun l θ t => ?_
  rw [← NatTrans.naturality_apply f θ x, ← NatTrans.naturality_apply g θ x]
  exact ConcreteCategory.congr_hom (congr_app h₃ l) ((K.map θ x, t) : (K ⊗ Δ[1]).obj l)

/-- The homotopy of a packed map. -/
theorem whiskerRight_pack_homotopy (b : K ⟶ bscNerve) (a : K ⟶ A) (H : K ⊗ Δ[1] ⟶ snglrNerve)
    (h₀ : ι₀ ≫ H = b ≫ bscNerveι) (h₁ : ι₁ ≫ H = a ≫ σ) :
    pack σ b a H h₀ h₁ ▷ Δ[1] ≫ homotopy σ = H := by
  ext m ⟨k, t⟩
  exact homotopy_pack b a H h₀ h₁ k t

/-- Mapping along a map of bases keeps the homotopy. -/
theorem whiskerRight_comap_homotopy {σ' : A' ⟶ snglrNerve} (f : A' ⟶ A) (h : f ≫ σ = σ') :
    comap f h ▷ Δ[1] ≫ homotopy σ = homotopy σ' :=
  rfl

end Components

variable (X : snglrNerve _⦋0⦌)

/-- The basics over a singular manifold. -/
abbrev ofVertex : SSet.{1} :=
  basicsOver (SSet.const X : Δ[0] ⟶ snglrNerve)

variable (N) in
/-- A point of `N` and a basic over `X` give a basic over the constant map. -/
def ofProd : N ⊗ ofVertex X ⟶ basicsOver (SSet.const X : N ⟶ snglrNerve) :=
  pack _ (snd _ _ ≫ toBsc _) (fst _ _) (snd _ _ ▷ Δ[1] ≫ homotopy _)
    (by rw [ι₀_comp_assoc, ι₀_homotopy, Category.assoc])
    (by rw [ι₁_comp_assoc, ι₁_homotopy, comp_const, comp_const, comp_const])

variable (N) in
/-- The basic of a pair. -/
theorem ofProd_toBsc : ofProd N X ≫ toBsc _ = snd _ _ ≫ toBsc _ :=
  pack_toBsc (σ := SSet.const X) _ _ _ _ _

variable (N) in
/-- The point of a pair. -/
theorem ofProd_base : ofProd N X ≫ base _ = fst _ _ :=
  pack_base (σ := SSet.const X) _ _ _ _ _

variable (N) in
/-- The homotopy of a pair. -/
theorem whiskerRight_ofProd_homotopy :
    ofProd N X ▷ Δ[1] ≫ homotopy _ = snd _ _ ▷ Δ[1] ≫ homotopy _ :=
  whiskerRight_pack_homotopy (σ := SSet.const X) _ _ _ _ _

variable (N) in
/-- A basic over the constant map has a point of `N` and is a basic over `X`. -/
def toProd : basicsOver (SSet.const X : N ⟶ snglrNerve) ⟶ N ⊗ ofVertex X :=
  lift (base _) (comap (stdSimplex.isTerminalObj₀.from N) (comp_const _ _))

variable (N) in
/-- A basic over the constant map is given by its point and its basic over `X`. -/
theorem toProd_ofProd : toProd N X ≫ ofProd N X = 𝟙 _ :=
  comp_pack_eq_id _ _ _ _ _ _ rfl rfl fun _ _ _ => rfl

variable (N) in
/-- A point of `N` and a basic over `X` are those of a basic over the constant map. -/
theorem ofProd_toProd : ofProd N X ≫ toProd N X = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, toProd, lift_fst, Category.id_comp, ofProd_base]
  · rw [Category.assoc, toProd, lift_snd, Category.id_comp]
    refine hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    · exact ofProd_toBsc N X
    · rw [comp_whiskerRight_assoc, whiskerRight_comap_homotopy]
      exact whiskerRight_ofProd_homotopy N X

variable {X} in
/-- Pairs are natural in the point. -/
theorem ofProd_comap (f : N' ⟶ N) :
    ofProd N' X ≫ comap f (comp_const f X) = f ▷ _ ≫ ofProd N X := by
  refine hom_ext ?_ ?_ ?_
  · refine (ofProd_toBsc N' X).trans ?_
    rw [Category.assoc, ofProd_toBsc, whiskerRight_snd_assoc]
  · rw [Category.assoc, comap_base, ← Category.assoc, ofProd_base, Category.assoc, ofProd_base,
      whiskerRight_fst]
  · rw [comp_whiskerRight_assoc, whiskerRight_comap_homotopy, comp_whiskerRight_assoc,
      whiskerRight_ofProd_homotopy, whiskerRight_ofProd_homotopy]
    rfl

end basicsOver

section Fibre

variable {X : snglrNerve _⦋0⦌} {v w : N ⟶ mfld B}

/-- The values of a family of structures on a singular manifold. -/
def fibreValue (w : N ⟶ mfld B) (hw : w ≫ forget B = SSet.const X) :
    N ⊗ basicsOver.ofVertex X ⟶ B.carrier :=
  basicsOver.ofProd N X ≫ basicsOver.comap w hw ≫ basicValue B

/-- The values lie over the basics. -/
theorem fibreValue_toBsc (hw : w ≫ forget B = SSet.const X) :
    fibreValue w hw ≫ B.toBsc = snd _ _ ≫ basicsOver.toBsc _ := by
  rw [fibreValue, Category.assoc, Category.assoc, basicValue_toBsc]
  exact basicsOver.ofProd_toBsc N X

/-- The values are natural in the parameter. -/
theorem fibreValue_comp (f : N' ⟶ N) (hw : w ≫ forget B = SSet.const X)
    (hf : (f ≫ w) ≫ forget B = SSet.const X) :
    fibreValue (f ≫ w) hf = f ▷ _ ≫ fibreValue w hw := by
  rw [fibreValue, fibreValue, ← reassoc_of% basicsOver.ofProd_comap f]
  rfl

/-- Every family of maps from the basics over `X` is one of structures on `X`. -/
theorem exists_fibreValue_eq (g : N ⊗ basicsOver.ofVertex X ⟶ B.carrier)
    (hg : g ≫ B.toBsc = snd _ _ ≫ basicsOver.toBsc _) :
    ∃ (w : N ⟶ mfld B) (hw : w ≫ forget B = SSet.const X), fibreValue w hw = g := by
  have h : (basicsOver.toProd N X ≫ g) ≫ B.toBsc = basicsOver.toBsc _ := by
    rw [Category.assoc, hg]
    rfl
  refine ⟨ofBasicValue _ (basicsOver.toProd N X ≫ g) h, ofBasicValue_forget _ _ h, ?_⟩
  rw [fibreValue, comap_ofBasicValue, ← Category.assoc, basicsOver.ofProd_toProd, Category.id_comp]

/-- A family of structures is determined by its values. -/
theorem fibreValue_injective (hv : v ≫ forget B = SSet.const X) (hw : w ≫ forget B = SSet.const X)
    (h : fibreValue v hv = fibreValue w hw) : v = w := by
  refine hom_ext_basicValue hv hw ?_
  have e := congrArg (basicsOver.toProd N X ≫ ·) h
  simpa only [fibreValue, reassoc_of% basicsOver.toProd_ofProd N X] using e

/-- Families of structures with homotopic values are homotopic. -/
theorem exists_homotopy_of_fibreValue (hv : v ≫ forget B = SSet.const X)
    (hw : w ≫ forget B = SSet.const X) (H : (N ⊗ basicsOver.ofVertex X) ⊗ Δ[1] ⟶ B.carrier)
    (hH : H ≫ B.toBsc = fst _ _ ≫ snd _ _ ≫ basicsOver.toBsc _) (h₀ : ι₀ ≫ H = fibreValue v hv)
    (h₁ : ι₁ ≫ H = fibreValue w hw) :
    ∃ G : N ⊗ Δ[1] ⟶ mfld B, ι₀ ≫ G = v ∧ ι₁ ≫ G = w ∧ G ≫ forget B = SSet.const X := by
  let s : (N ⊗ Δ[1]) ⊗ basicsOver.ofVertex X ⟶ (N ⊗ basicsOver.ofVertex X) ⊗ Δ[1] :=
    lift (fst _ _ ▷ _) (fst _ _ ≫ snd _ _)
  obtain ⟨G, hG, e⟩ := exists_fibreValue_eq (s ≫ H) (by
    rw [Category.assoc, hH, lift_fst_assoc, whiskerRight_snd_assoc])
  have hf : ∀ f : N ⟶ N ⊗ Δ[1], (f ≫ G) ≫ forget B = SSet.const X := fun f => by
    rw [Category.assoc, hG, comp_const]
  refine ⟨G, fibreValue_injective (hf _) hv ?_, fibreValue_injective (hf _) hw ?_, hG⟩
  · rw [fibreValue_comp _ hG, e, ← h₀]
    rfl
  · rw [fibreValue_comp _ hG, e, ← h₁]
    rfl

end Fibre

end BManifold
