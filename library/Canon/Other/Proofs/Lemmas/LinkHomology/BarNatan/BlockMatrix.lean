import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Splitting

/-!
# Matrices of blocks and homogeneous retractions

An endomorphism of a biproduct is given by its entries, summands that correspond give isomorphic
biproducts, and formal direct sums placed side by side form one. A deformation retraction is
homogeneous if its three matrices respect the degrees of the summands; such retractions compose
and pass to cones.
-/

namespace CategoryTheory

open Limits

variable {C : Type*} [Category C] [Preadditive C]

namespace Limits.Bicone

variable {κ κ' : Type*} [Fintype κ] [Fintype κ'] {F : κ → C} {F' : κ' → C} (b : Bicone F)
  (b' : Bicone F')

/-- The endomorphism with given entries between the summands. -/
def matrix (E : ∀ i j, F i ⟶ F j) : b.pt ⟶ b.pt :=
  ∑ i, ∑ j, b.π i ≫ E i j ≫ b.ι j

variable {b b'}

omit [Fintype κ] in
theorem ι_comp_π_of_ne {i j : κ} (h : i ≠ j) : b.ι i ≫ b.π j = 0 := by
  classical
  rw [b.ι_π, dif_neg h]

theorem entry_matrix (E : ∀ i j, F i ⟶ F j) (i j : κ) : b.entry (b.matrix E) i j = E i j := by
  classical
  simp only [entry, matrix, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  rw [Finset.sum_eq_single i (fun a _ ha => Finset.sum_eq_zero fun c _ => by
      rw [reassoc_of% ι_comp_π_of_ne (b := b) (Ne.symm ha), zero_comp])
    (fun h => absurd (Finset.mem_univ i) h),
    Finset.sum_eq_single j (fun c _ hc => by
      rw [ι_comp_π_of_ne hc]; simp)
    (fun h => absurd (Finset.mem_univ j) h)]
  simp

/-- Maps between two biproducts are equal if their entries are. -/
theorem hom_ext_entry (ht : ∑ i, b.π i ≫ b.ι i = 𝟙 b.pt) (ht' : ∑ i, b'.π i ≫ b'.ι i = 𝟙 b'.pt)
    {x y : b.pt ⟶ b'.pt} (h : ∀ i j, b.ι i ≫ x ≫ b'.π j = b.ι i ≫ y ≫ b'.π j) : x = y := by
  have key : ∀ z : b.pt ⟶ b'.pt,
      z = ∑ i, b.π i ≫ ∑ j, (b.ι i ≫ z ≫ b'.π j) ≫ b'.ι j := fun z => by
    simp only [Category.assoc, ← Preadditive.comp_sum, ht', Category.comp_id]
    simp only [← Category.assoc, ← Preadditive.sum_comp, ht, Category.id_comp]
  rw [key x, key y]
  simp only [h]

variable (ht : ∑ i, b.π i ≫ b.ι i = 𝟙 b.pt) (ht' : ∑ i, b'.π i ≫ b'.ι i = 𝟙 b'.pt)
  (π : κ ≃ κ') (f : ∀ i, F i ≅ F' (π i))

/-- Summands that correspond up to isomorphism give isomorphic biproducts. -/
@[simps]
def isoOfEquiv : b.pt ≅ b'.pt where
  hom := ∑ i, b.π i ≫ (f i).hom ≫ b'.ι (π i)
  inv := ∑ i, b'.π (π i) ≫ (f i).inv ≫ b.ι i
  hom_inv_id := by
    classical
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ht
    rw [Finset.sum_eq_single i (fun j _ hj => by
        rw [reassoc_of% ι_comp_π_of_ne (b := b') (π.injective.ne hj), zero_comp,
          comp_zero, comp_zero])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp
  inv_hom_id := by
    classical
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((π.sum_comp
      fun i' => b'.π i' ≫ b'.ι i').trans ht')
    rw [Finset.sum_eq_single i (fun j _ hj => by
        rw [reassoc_of% ι_comp_π_of_ne (b := b) hj, zero_comp, comp_zero, comp_zero])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp

theorem ι_comp_isoOfEquiv_hom (i : κ) :
    b.ι i ≫ (isoOfEquiv ht ht' π f).hom = (f i).hom ≫ b'.ι (π i) := by
  classical
  simp only [isoOfEquiv_hom, Preadditive.comp_sum]
  rw [Finset.sum_eq_single i (fun j _ hj => by
      rw [reassoc_of% ι_comp_π_of_ne (b := b) (Ne.symm hj), zero_comp])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp

theorem isoOfEquiv_hom_comp_π (i : κ) :
    (isoOfEquiv ht ht' π f).hom ≫ b'.π (π i) = b.π i ≫ (f i).hom := by
  classical
  simp only [isoOfEquiv_hom, Preadditive.sum_comp, Category.assoc]
  rw [Finset.sum_eq_single i (fun j _ hj => by
      rw [ι_comp_π_of_ne (π.injective.ne hj), comp_zero, comp_zero])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp

/-- Such an isomorphism commutes with endomorphisms whose entries correspond. -/
theorem comp_isoOfEquiv_hom (d : b.pt ⟶ b.pt) (d' : b'.pt ⟶ b'.pt)
    (h : ∀ i j, b.entry d i j ≫ (f j).hom = (f i).hom ≫ b'.entry d' (π i) (π j)) :
    d ≫ (isoOfEquiv ht ht' π f).hom = (isoOfEquiv ht ht' π f).hom ≫ d' := by
  refine hom_ext_entry ht ht' fun i j' => ?_
  obtain ⟨j, rfl⟩ := π.surjective j'
  rw [Category.assoc, isoOfEquiv_hom_comp_π, Category.assoc, reassoc_of% ι_comp_isoOfEquiv_hom]
  simpa only [entry, Category.assoc] using h i j

/-- If nothing maps from the second of two summands to the first, the entries on the diagonal
square to zero when the whole does. -/
theorem entry_self_comp_self {G : Bool → C} {W : Bicone G} {d : W.pt ⟶ W.pt}
    (ht : ∑ i, W.π i ≫ W.ι i = 𝟙 W.pt) (hlow : W.entry d true false = 0) (hd : d ≫ d = 0)
    (i : Bool) : W.entry d i i ≫ W.entry d i i = 0 := by
  have q := sum_entry_comp_entry ht hd i i
  cases i <;> simpa [Fintype.sum_bool, hlow] using q

omit [Fintype κ'] in
theorem eq_sum_comp_ι (ht : ∑ i, b.π i ≫ b.ι i = 𝟙 b.pt) {X : C} (f : X ⟶ b.pt) :
    f = ∑ i, (f ≫ b.π i) ≫ b.ι i := by
  simp only [Category.assoc, ← Preadditive.comp_sum, ht, Category.comp_id]

omit [Fintype κ'] in
theorem eq_sum_π_comp (ht : ∑ i, b.π i ≫ b.ι i = 𝟙 b.pt) {X : C} (f : b.pt ⟶ X) :
    f = ∑ i, b.π i ≫ b.ι i ≫ f := by
  simp only [← Category.assoc, ← Preadditive.sum_comp, ht, Category.id_comp]

end Limits.Bicone

namespace DeformationRetraction

variable {X Y : C} {d : X ⟶ X} {d' : Y ⟶ Y} (r : DeformationRetraction d d')

theorem eq_comp : d' = r.g ≫ d ≫ r.f := by
  rw [r.comm_f, ← Category.assoc, r.g_f, Category.id_comp]

include r in
theorem comp_self_eq_zero (hd : d ≫ d = 0) : d' ≫ d' = 0 := by
  calc d' ≫ d' = r.g ≫ (d ≫ d) ≫ r.f := by
        simp only [Category.assoc, r.comm_f, reassoc_of% r.comm_f, reassoc_of% r.g_f]
    _ = 0 := by simp [hd]

end DeformationRetraction

namespace Mat_

/-- The formal direct sum of finitely many formal direct sums, as a biproduct. -/
noncomputable def sigmaBicone {κ : Type} [Fintype κ] [DecidableEq κ] (F : κ → Mat_ C) :
    Bicone F :=
  splitting ⟨Σ a, (F a).ι, fun x => (F x.1).X x.2⟩ (Equiv.refl _) (fun a => (F a).X)
    fun _ => Iso.refl _

theorem sigmaBicone_total {κ : Type} [Fintype κ] [DecidableEq κ] (F : κ → Mat_ C) :
    ∑ a, (sigmaBicone F).π a ≫ (sigmaBicone F).ι a = 𝟙 (sigmaBicone F).pt :=
  splitting_total _ _ _ _

theorem sigmaBicone_ι_comp_π_apply {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ']
    [DecidableEq κ'] (F : κ → Mat_ C) (F' : κ' → Mat_ C)
    (d : (sigmaBicone F).pt ⟶ (sigmaBicone F').pt) (a : κ) (a' : κ') (i : (F a).ι)
    (j : (F' a').ι) :
    ((sigmaBicone F).ι a ≫ d ≫ (sigmaBicone F').π a') i j = d ⟨a, i⟩ ⟨a', j⟩ := by
  refine (ofBlock_comp_toBlock (M := (sigmaBicone F).pt) (N := (sigmaBicone F').pt)
    (Equiv.refl _) (fun a => (F a).X) (fun _ => Iso.refl _) (Equiv.refl _) (fun a => (F' a).X)
    (fun _ => Iso.refl _) d a a' i j).trans ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

theorem supportedIn_sigmaBicone {κ : Type} [Fintype κ] [DecidableEq κ] (F : κ → Mat_ C)
    (deg : ∀ a, (F a).ι → ℤ) (a : κ) :
    SupportedIn (M := (sigmaBicone F).pt) (fun x => deg x.1 x.2) (deg a) 0
        ((sigmaBicone F).π a) ∧
      SupportedIn (N := (sigmaBicone F).pt) (deg a) (fun x => deg x.1 x.2) 0
        ((sigmaBicone F).ι a) :=
  ⟨supportedIn_splitting_π (deg := fun x : (a : κ) × (F a).ι => deg x.1 x.2) (deg' := deg)
      (sigmaBicone F).pt (Equiv.refl _) (fun a => (F a).X) (fun _ => Iso.refl _) a
      fun _ => (add_zero _).symm,
    supportedIn_splitting_ι (deg := fun x : (a : κ) × (F a).ι => deg x.1 x.2) (deg' := deg)
      (sigmaBicone F).pt (Equiv.refl _) (fun a => (F a).X) (fun _ => Iso.refl _) a
      fun _ => (add_zero _).symm⟩

section Homogeneous

variable {M N K : Mat_ C} {deg : M.ι → ℤ} {deg' : N.ι → ℤ} {deg'' : K.ι → ℤ}

theorem SupportedIn.sum {α : Type*} {s : Finset α} {G : α → (M ⟶ N)} {n : ℤ}
    (h : ∀ a ∈ s, SupportedIn deg deg' n (G a)) : SupportedIn deg deg' n (∑ a ∈ s, G a) :=
  fun i j hij => (sum_apply s G i j).trans (Finset.sum_eq_zero fun a ha => h a ha i j hij)

/-- A deformation retraction by matrices homogeneous for given degrees of the summands: of
degree zero either way, with a homotopy of degree minus one. -/
structure IsHomogeneous (deg : M.ι → ℤ) (deg' : N.ι → ℤ) {d : M ⟶ M} {d' : N ⟶ N}
    (R : DeformationRetraction d d') : Prop where
  supported_f : SupportedIn deg deg' 0 R.f
  supported_g : SupportedIn deg' deg 0 R.g
  supported_h : SupportedIn deg deg (-1) R.h

variable {d : M ⟶ M} {d' : N ⟶ N} {d'' : K ⟶ K}

theorem IsHomogeneous.trans {r : DeformationRetraction d d'} {r' : DeformationRetraction d' d''}
    (h : IsHomogeneous deg deg' r) (h' : IsHomogeneous deg' deg'' r') :
    IsHomogeneous deg deg'' (r.trans r') where
  supported_f := h.1.comp h'.1 (add_zero 0)
  supported_g := h'.2.comp h.2 (add_zero 0)
  supported_h := h.3.add (h.1.comp (h'.3.comp h.2 (add_zero (-1))) (zero_add (-1)))

theorem isHomogeneous_ofIso {e : M ≅ N} (he : d ≫ e.hom = e.hom ≫ d')
    (h : SupportedIn deg deg' 0 e.hom) (h' : SupportedIn deg' deg 0 e.inv) :
    IsHomogeneous deg deg' (DeformationRetraction.ofIso e he) :=
  ⟨h, h', supportedIn_zero⟩

variable {F G : Bool → Mat_ C} {b : Bicone F} {b' : Bicone G} {D : b.pt ⟶ b.pt}
  {D' : b'.pt ⟶ b'.pt} {ht : ∑ i, b.π i ≫ b.ι i = 𝟙 b.pt} {hlow : b.entry D true false = 0}
  {ht' : ∑ i, b'.π i ≫ b'.ι i = 𝟙 b'.pt} {hlow' : b'.entry D' true false = 0} {hd : D ≫ D = 0}
  {δ : b.pt.ι → ℤ} {δ' : b'.pt.ι → ℤ} {δF : ∀ a, (F a).ι → ℤ} {δG : ∀ a, (G a).ι → ℤ}
  (hπ : ∀ a, SupportedIn δ (δF a) 0 (b.π a)) (hι : ∀ a, SupportedIn (δF a) δ 0 (b.ι a))
  (hπ' : ∀ a, SupportedIn δ' (δG a) 0 (b'.π a)) (hι' : ∀ a, SupportedIn (δG a) δ' 0 (b'.ι a))
  (hD : SupportedIn δ δ 1 D)

include hπ hι hπ' hι' hD

theorem isHomogeneous_coneSource {e : F true ≅ G true}
    {he : b.entry D true true ≫ e.hom = e.hom ≫ b'.entry D' true true}
    {r : DeformationRetraction (b.entry D false false) (b'.entry D' false false)}
    {hψ : r.g ≫ b.entry D false true ≫ e.hom = b'.entry D' false true}
    (h : IsHomogeneous (δF false) (δG false) r) (h₁ : SupportedIn (δF true) (δG true) 0 e.hom)
    (h₂ : SupportedIn (δG true) (δF true) 0 e.inv) :
    IsHomogeneous δ δ' (DeformationRetraction.coneSource b D ht hlow b' D' ht' hlow' hd e he r hψ)
    where
  supported_f :=
    (((hπ false).comp (h.1.comp (hι' false) (add_zero 0)) (add_zero 0)).sub
      ((hπ false).comp (h.3.comp (((hι false).comp (hD.comp (hπ true) (add_zero 1))
        (zero_add 1)).comp (h₁.comp (hι' true) (add_zero 0)) (add_zero 1)) (neg_add_cancel 1))
        (add_zero 0))).add
    ((hπ true).comp (h₁.comp (hι' true) (add_zero 0)) (add_zero 0))
  supported_g := ((hπ' false).comp (h.2.comp (hι false) (add_zero 0)) (add_zero 0)).add
    ((hπ' true).comp (h₂.comp (hι true) (add_zero 0)) (add_zero 0))
  supported_h := (hπ false).comp (h.3.comp (hι false) (add_zero (-1))) (zero_add (-1))

theorem isHomogeneous_coneTarget {e : F false ≅ G false}
    {he : b.entry D false false ≫ e.hom = e.hom ≫ b'.entry D' false false}
    {r : DeformationRetraction (b.entry D true true) (b'.entry D' true true)}
    {hψ : e.inv ≫ b.entry D false true ≫ r.f = b'.entry D' false true}
    (h : IsHomogeneous (δF true) (δG true) r) (h₁ : SupportedIn (δF false) (δG false) 0 e.hom)
    (h₂ : SupportedIn (δG false) (δF false) 0 e.inv) :
    IsHomogeneous δ δ' (DeformationRetraction.coneTarget b D ht hlow b' D' ht' hlow' hd e he r hψ)
    where
  supported_f := ((hπ false).comp (h₁.comp (hι' false) (add_zero 0)) (add_zero 0)).add
    ((hπ true).comp (h.1.comp (hι' true) (add_zero 0)) (add_zero 0))
  supported_g :=
    (((hπ' false).comp (h₂.comp (hι false) (add_zero 0)) (add_zero 0)).sub
      ((hπ' false).comp (h₂.comp (((hι false).comp (hD.comp (hπ true) (add_zero 1))
        (zero_add 1)).comp (h.3.comp (hι true) (add_zero (-1))) (add_neg_cancel 1)) (add_zero 0))
        (add_zero 0))).add
    ((hπ' true).comp (h.2.comp (hι true) (add_zero 0)) (add_zero 0))
  supported_h := (hπ true).comp (h.3.comp (hι true) (add_zero (-1))) (zero_add (-1))

end Homogeneous

end Mat_

end CategoryTheory
