import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ChainSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ClosedComponents
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.FirstTensor

/-!
# Chains in Segal spaces are given by overlapping parts

In an injectively fibrant multi-simplicial space which is a Segal space in the first direction a
chain on two overlapping intervals which cover it extends to the whole, relative to any part.

## Main results

* `Canon.MultiSimplicialSpace.exists_chain_extension`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace Canon

namespace SimplicialSpace

open SSet.stdSimplex

/-- The union of the two faces given by intervals covering `[p + r + l]` with overlap of length
`r`. -/
def intervalsPart (p r l : ℕ) : (Δ[p + r + l] : SSet.{0}).Subcomplex :=
  face (Finset.univ.filter fun x ↦ (x : ℕ) ≤ p + r) ⊔
    face (Finset.univ.filter fun x ↦ p ≤ (x : ℕ))

/-- A simplex lies in that union when it lies in one of the intervals. -/
theorem mem_intervalsPart_iff {p r l : ℕ} {d : SimplexCategoryᵒᵖ}
    (x : (Δ[p + r + l] : SSet.{0}).obj d) :
    x ∈ (intervalsPart p r l).obj d ↔ (∀ i, ((objEquiv x).toOrderHom i : ℕ) ≤ p + r) ∨
      ∀ i, p ≤ ((objEquiv x).toOrderHom i : ℕ) := by
  induction d using Opposite.rec with | _ d
  induction d using SimplexCategory.rec with | _ d
  simp only [intervalsPart]
  change (x ∈ (face _).obj _ ∨ x ∈ (face _).obj _) ↔ _
  simp only [mem_face_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- Restriction to two covering intervals is a trivial fibration in a Segal space. -/
theorem restrictionEquivalences_intervalsPart {X : SimplicialSpace} (hF : X.IsDiscretelyFibrant)
    (hX : X.IsSegalSpace) (p r l : ℕ) : X.restrictionEquivalences (intervalsPart p r l).ι := by
  let T : Finset (Fin (p + r + l + 1)) := Finset.univ.filter fun x ↦ (x : ℕ) ≤ p + r
  let q : Fin (p + r + l + 1) := ⟨p, by omega⟩
  have facets : ∀ U : Finset (Fin (p + r + l + 1)), q ∈ U →
      X.RestrictsEquivalently (face (U.filter (· ≤ q)) ⊔ face (U.filter (q ≤ ·))) (face U) :=
    fun U hq ↦ by
      obtain ⟨h, hh⟩ := innerAnodyne_facets U.card _ U ∅ le_rfl hq (Finset.empty_subset _) rfl
      have key : ∀ (P : (Δ[p + r + l] : SSet.{0}).Subcomplex) (h : P ≤ face U),
          SSet.innerAnodyneExtensions (SSet.Subcomplex.homOfLE h) →
            X.RestrictsEquivalently P (face U) := fun P h hh ↦
        ⟨h, restrictionEquivalences_of_innerAnodyne hF hX hh⟩
      rw [Finset.sup_empty, sup_bot_eq] at h
      refine key _ h ?_
      convert hh using 2 <;> rw [Finset.sup_empty, sup_bot_eq]
  let A₀ : (Δ[p + r + l] : SSet.{0}).Subcomplex :=
    face (Finset.univ.filter (· ≤ q)) ⊔ face (Finset.univ.filter (q ≤ ·))
  have h₀ : X.RestrictsEquivalently A₀ ⊤ := face_univ (p + r + l) ▸ facets _ (Finset.mem_univ q)
  have h₁ := facets T (Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_add_right p r⟩)
  have e : A₀ ⊓ face T = face (T.filter (· ≤ q)) ⊔ face (T.filter (q ≤ ·)) := by
    rw [subcomplex_sup_inf, face_inter_face, face_inter_face]
    congr 2 <;>
    · ext x
      simp only [Finset.inf_eq_inter, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
        true_and, T]
      tauto
  rw [← e] at h₁
  have e' : A₀ ⊔ face T = intervalsPart p r l := by
    refine le_antisymm (sup_le (sup_le ?_ ?_) le_sup_left) (sup_le le_sup_right ?_)
    · exact le_sup_of_le_left ((face_le_face_iff _ _).2 fun x hx ↦ by
        simp [q, Fin.le_def] at hx ⊢
        omega)
    · exact le_sup_of_le_right ((face_le_face_iff _ _).2 fun x hx ↦ by
        simpa [q, Fin.le_def] using hx)
    · exact le_sup_of_le_left (le_sup_of_le_right ((face_le_face_iff _ _).2 fun x hx ↦ by
        simpa [q, Fin.le_def] using hx))
  obtain ⟨h, hh⟩ := (e' ▸ h₁.sup).of_trans_right hF le_top h₀
  have := restrictionEquivalences_comp hh
    (restrictionEquivalences_of_isIso X (⊤ : (Δ[p + r + l] : SSet.{0}).Subcomplex).ι)
  rwa [SSet.Subcomplex.homOfLE_ι] at this

end SimplicialSpace

namespace MultiSimplicialSpace

variable {n : ℕ} {X : MultiSimplicialSpace.{0} (n + 1)} {A B : MultiSimplicialSpace.{0} n}

/-- A monotone map of initial segments of the natural numbers as a map of ordinals. -/
def ordinalMap {a b : ℕ} (f : ℕ → ℕ) (hf : Monotone f) (hb : ∀ i ≤ a, f i ≤ b) :
    (⦋a⦌ : SimplexCategory) ⟶ ⦋b⦌ :=
  SimplexCategory.Hom.mk ⟨fun i ↦ ⟨f i.val, Nat.lt_succ_of_le (hb _ (Nat.le_of_lt_succ i.isLt))⟩,
    fun _ _ h ↦ hf h⟩

/-- Two maps out of a product with a simplicial set which agree where two subcomplexes meet glue
to a map out of the product with their union. -/
theorem exists_map_sup {L : SSet.{0}} (K₁ K₂ : L.Subcomplex) (Ψ₁ Ψ₂ : firstTensor B L ⟶ X)
    (h : ∀ (j : (MultiSimplex (n + 1))ᵒᵖ) (m) (z : ((firstTensor B L).obj j).obj m),
      z.2 ∈ K₁.obj (op (j.unop 0)) → z.2 ∈ K₂.obj (op (j.unop 0)) →
        (Ψ₁.app j).app m z = (Ψ₂.app j).app m z) :
    ∃ φ : firstTensor B ((K₁ ⊔ K₂ : L.Subcomplex) : SSet.{0}) ⟶ X, ∀ j m z,
      (z.2.1 ∈ K₁.obj (op (j.unop 0)) → (φ.app j).app m z =
        (Ψ₁.app j).app m (((firstTensorMap (𝟙 B) (K₁ ⊔ K₂).ι).app j).app m z)) ∧
      (z.2.1 ∈ K₂.obj (op (j.unop 0)) → (φ.app j).app m z =
        (Ψ₂.app j).app m (((firstTensorMap (𝟙 B) (K₁ ⊔ K₂).ι).app j).app m z)) := by
  classical
  let T := firstTensor B ((K₁ ⊔ K₂ : L.Subcomplex) : SSet.{0})
  let incl : T ⟶ firstTensor B L := firstTensorMap (𝟙 B) (K₁ ⊔ K₂).ι
  let val : ∀ j m, (T.obj j).obj m → (X.obj j).obj m := fun j m z ↦
    if z.2.1 ∈ K₁.obj (op (j.unop 0)) then (Ψ₁.app j).app m ((incl.app j).app m z)
    else (Ψ₂.app j).app m ((incl.app j).app m z)
  have val₁ : ∀ {j m} (z : (T.obj j).obj m), z.2.1 ∈ K₁.obj (op (j.unop 0)) →
      val j m z = (Ψ₁.app j).app m ((incl.app j).app m z) := fun z hz ↦ if_pos hz
  have val₂ : ∀ {j m} (z : (T.obj j).obj m), z.2.1 ∈ K₂.obj (op (j.unop 0)) →
      val j m z = (Ψ₂.app j).app m ((incl.app j).app m z) := fun {j m} z hz ↦ by
    by_cases h' : z.2.1 ∈ K₁.obj (op (j.unop 0))
    · exact (val₁ z h').trans (h j m _ h' hz)
    · exact if_neg h'
  have mem : ∀ {j j' : (MultiSimplex (n + 1))ᵒᵖ} (α : j ⟶ j') {m} (z : (T.obj j).obj m)
      (K : L.Subcomplex), z.2.1 ∈ K.obj (op (j.unop 0)) →
        ((T.map α).app m z).2.1 ∈ K.obj (op (j'.unop 0)) :=
    fun {j j'} α {m} z K hz ↦ K.map (α.unop 0).op hz
  refine ⟨
    { app := fun j ↦
        { app := fun m ↦ ↾val j m
          naturality := fun m m' g ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
            rcases z.2.2 with hz | hz
            · exact (val₁ ((T.obj j).map g z) hz).trans
                ((congrArg ((Ψ₁.app j).app m') (NatTrans.naturality_apply (incl.app j) g z)).trans
                  ((NatTrans.naturality_apply (Ψ₁.app j) g _).trans
                    (congrArg ((X.obj j).map g) (val₁ z hz).symm)))
            · exact (val₂ ((T.obj j).map g z) hz).trans
                ((congrArg ((Ψ₂.app j).app m') (NatTrans.naturality_apply (incl.app j) g z)).trans
                  ((NatTrans.naturality_apply (Ψ₂.app j) g _).trans
                    (congrArg ((X.obj j).map g) (val₂ z hz).symm))) }
      naturality := fun j j' α ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
        rcases z.2.2 with hz | hz
        · refine (val₁ ((T.map α).app m z) (mem α z K₁ hz)).trans ((ConcreteCategory.congr_hom
            (NatTrans.congr_app ((incl ≫ Ψ₁).naturality α) m) z).trans ?_)
          exact congrArg (fun y ↦ (X.map α).app m y) (val₁ z hz).symm
        · refine (val₂ ((T.map α).app m z) (mem α z K₂ hz)).trans ((ConcreteCategory.congr_hom
            (NatTrans.congr_app ((incl ≫ Ψ₂).naturality α) m) z).trans ?_)
          exact congrArg (fun y ↦ (X.map α).app m y) (val₂ z hz).symm },
    fun j m z ↦ ⟨val₁ z, val₂ z⟩⟩

/-- In an injectively fibrant space which is a Segal space in the first direction two overlapping
chains which agree on the overlap extend, relative to any part, to a chain on their union. -/
theorem exists_chain_extension (hX : IsInjectivelyFibrant X)
    (hS : ∀ l, (X.direction 0 l).IsSegalSpace) (p r l : ℕ)
    (x : Fin (p + r + l + 1) → X.Object) (i : A ⟶ B) [Mono i]
    (u : A ⟶ chainSpace (a := ⦋p + r + l⦌) x)
    (v₁ : B ⟶ chainSpace (a := ⦋p + r⦌) (x ∘ (frontPart p r l).toOrderHom))
    (v₂ : B ⟶ chainSpace (a := ⦋r + l⦌) (x ∘ (backPart p r l).toOrderHom))
    (hv : v₁ ≫ chainι _ ≫ X.slice.map (frontOverlap p r).op =
      v₂ ≫ chainι _ ≫ X.slice.map (backOverlap r l).op)
    (h₁ : i ≫ v₁ = u ≫ chainRestrict (frontPart p r l) x)
    (h₂ : i ≫ v₂ = u ≫ chainRestrict (backPart p r l) x) :
    ∃ w : B ⟶ chainSpace (a := ⦋p + r + l⦌) x, i ≫ w = u ∧
      w ≫ chainRestrict (frontPart p r l) x = v₁ ∧
      w ≫ chainRestrict (backPart p r l) x = v₂ := by
  classical
  let ρ₁ : (⦋p + r + l⦌ : SimplexCategory) ⟶ ⦋p + r⦌ := ordinalMap (fun i ↦ min i (p + r))
    (fun a b h ↦ by simp only; omega) fun i _ ↦ min_le_right _ _
  let ρ₂ : (⦋p + r + l⦌ : SimplexCategory) ⟶ ⦋r + l⦌ := ordinalMap (fun i ↦ i - p)
    (fun a b h ↦ by simp only; omega) fun i h ↦ by omega
  let ρ₀ : (⦋p + r + l⦌ : SimplexCategory) ⟶ ⦋r⦌ := ordinalMap (fun i ↦ min (i - p) r)
    (fun a b h ↦ by simp only; omega) fun i _ ↦ min_le_right _ _
  let Ψ₁ := spreadHom (X := X) ((v₁ ≫ chainι _) ≫ X.slice.map ρ₁.op)
  let Ψ₂ := spreadHom (X := X) ((v₂ ≫ chainι _) ≫ X.slice.map ρ₂.op)
  let K := SimplicialSpace.intervalsPart p r l
  -- at a simplex of an interval the spread map only sees the chain there
  have spread_eq : ∀ {a b : SimplexCategory} {C : MultiSimplicialSpace.{0} n}
      (u : C ⟶ X.slice.obj (op a)) (θ : b ⟶ a) (j : (MultiSimplex (n + 1))ᵒᵖ) {m}
      (z : (C.obj ((MultiSimplex.omitFirst n).op.obj j)).obj m) (g : j.unop 0 ⟶ b),
      ((spreadHom (u ≫ X.slice.map θ.op)).app j).app m (z, SSet.stdSimplex.objEquiv.symm g) =
        ((spreadHom u).app j).app m (z, SSet.stdSimplex.objEquiv.symm (g ≫ θ)) :=
    fun {a b C} u θ j {m} z g ↦ ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (firstTensorMap_right_spreadHom θ u).symm j) m) _
  have front_ext : ∀ {j : SimplexCategory} (f : j ⟶ ⦋p + r + l⦌),
      (∀ t, (f.toOrderHom t : ℕ) ≤ p + r) → f ≫ ρ₁ ≫ frontPart p r l = f := fun f hf ↦ by
    ext t
    exact (Nat.zero_add _).trans (min_eq_left (hf t))
  have back_ext : ∀ {j : SimplexCategory} (f : j ⟶ ⦋p + r + l⦌),
      (∀ t, p ≤ (f.toOrderHom t : ℕ)) → f ≫ ρ₂ ≫ backPart p r l = f := fun f hf ↦ by
    ext t
    exact Nat.add_sub_cancel' (hf t)
  have overlap : ∀ (j : (MultiSimplex (n + 1))ᵒᵖ) {m}
      (z : (B.obj ((MultiSimplex.omitFirst n).op.obj j)).obj m) (f : j.unop 0 ⟶ ⦋p + r + l⦌),
      (∀ t, (f.toOrderHom t : ℕ) ≤ p + r) → (∀ t, p ≤ (f.toOrderHom t : ℕ)) →
      (Ψ₁.app j).app m (z, SSet.stdSimplex.objEquiv.symm f) =
        (Ψ₂.app j).app m (z, SSet.stdSimplex.objEquiv.symm f) := fun j m z f hf hf' ↦ by
    have e₁ : f ≫ ρ₁ = (f ≫ ρ₀) ≫ frontOverlap p r := by
      ext t
      have := hf t; have := hf' t
      change min _ (p + r) = p + min (_ - p) r
      omega
    have e₂ : f ≫ ρ₂ = (f ≫ ρ₀) ≫ backOverlap r l := by
      ext t
      have := hf t; have := hf' t
      change _ - p = 0 + min (_ - p) r
      omega
    refine (spread_eq _ ρ₁ j z f).trans (Eq.trans ?_ (spread_eq _ ρ₂ j z f).symm)
    refine Eq.trans ?_ ((congrArg (fun q ↦ ((spreadHom (v₂ ≫ chainι _)).app j).app m
      (z, SSet.stdSimplex.objEquiv.symm q)) e₂.symm))
    refine (congrArg (fun q ↦ ((spreadHom (v₁ ≫ chainι _)).app j).app m
      (z, SSet.stdSimplex.objEquiv.symm q)) e₁).trans ?_
    refine (spread_eq _ (frontOverlap p r) j z _).symm.trans
      (Eq.trans ?_ (spread_eq _ (backOverlap r l) j z _))
    exact congrArg (fun q ↦ ((spreadHom q).app j).app m
      (z, SSet.stdSimplex.objEquiv.symm (f ≫ ρ₀)))
        ((Category.assoc _ _ _).trans (hv.trans (Category.assoc _ _ _).symm))
  let K₁ : (Δ[p + r + l] : SSet.{0}).Subcomplex :=
    SSet.stdSimplex.face (Finset.univ.filter fun x ↦ (x : ℕ) ≤ p + r)
  let K₂ : (Δ[p + r + l] : SSet.{0}).Subcomplex :=
    SSet.stdSimplex.face (Finset.univ.filter fun x ↦ p ≤ (x : ℕ))
  have mem₁ : ∀ {d : SimplexCategory} (f : (Δ[p + r + l] : SSet.{0}).obj (op d)),
      f ∈ K₁.obj (op d) ↔
        ∀ t, ((SSet.stdSimplex.objEquiv f).toOrderHom t : ℕ) ≤ p + r := fun {d} f ↦ by
    induction d using SimplexCategory.rec with | _ d
    simp only [K₁, SSet.stdSimplex.mem_face_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have mem₂ : ∀ {d : SimplexCategory} (f : (Δ[p + r + l] : SSet.{0}).obj (op d)),
      f ∈ K₂.obj (op d) ↔
        ∀ t, p ≤ ((SSet.stdSimplex.objEquiv f).toOrderHom t : ℕ) := fun {d} f ↦ by
    induction d using SimplexCategory.rec with | _ d
    simp only [K₂, SSet.stdSimplex.mem_face_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  obtain ⟨φ, hφ⟩ := exists_map_sup K₁ K₂ Ψ₁ Ψ₂ fun j m z hz hz' ↦
    overlap j z.1 (SSet.stdSimplex.objEquiv z.2) ((mem₁ z.2).1 hz) ((mem₂ z.2).1 hz')
  have hres : ∀ m : MultiSimplex (n + 1),
      (X.direction 0 m).restrictionEquivalences (SSet.stdSimplex.{0}.obj (m 0) ◁ K.ι) := fun m ↦
    have hF := isDiscretelyFibrant_direction hX 0 m
    SimplicialSpace.restrictionEquivalences_power_iff K.ι |>.1
      (SimplicialSpace.restrictionEquivalences_intervalsPart (hF.power _)
        (hF.isSegalSpace_power (hS m) _) p r l)
  have compat : firstTensorMap i (𝟙 (K : SSet.{0})) ≫ φ =
      firstTensorMap (𝟙 A) K.ι ≫ spreadHom (u ≫ chainι _) := by
    refine NatTrans.ext (funext fun j ↦ SSet.hom_ext fun m ↦
      ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
    let f : j.unop 0 ⟶ ⦋p + r + l⦌ := SSet.stdSimplex.objEquiv z.2.1
    change (φ.app j).app m (((firstTensorMap i (𝟙 (K : SSet.{0}))).app j).app m z) =
      ((spreadHom (u ≫ chainι _)).app j).app m (z.1, SSet.stdSimplex.objEquiv.symm f)
    rcases (SimplicialSpace.mem_intervalsPart_iff _).1 z.2.2 with h | h
    · refine ((hφ _ _ _).1 ((mem₁ _).2 h)).trans (Eq.trans ?_ (congrArg
        (fun q ↦ ((spreadHom (u ≫ chainι _)).app j).app m
          (z.1, SSet.stdSimplex.objEquiv.symm q)) (front_ext f h)))
      refine Eq.trans ?_ (spread_eq _ (ρ₁ ≫ frontPart p r l) j z.1 f)
      rw [op_comp, X.slice.map_comp, Category.assoc, ← chainRestrict_ι_assoc, ← reassoc_of% h₁]
      rfl
    · refine ((hφ _ _ _).2 ((mem₂ _).2 h)).trans (Eq.trans ?_ (congrArg
        (fun q ↦ ((spreadHom (u ≫ chainι _)).app j).app m
          (z.1, SSet.stdSimplex.objEquiv.symm q)) (back_ext f h)))
      refine Eq.trans ?_ (spread_eq _ (ρ₂ ≫ backPart p r l) j z.1 f)
      rw [op_comp, X.slice.map_comp, Category.assoc, ← chainRestrict_ι_assoc, ← reassoc_of% h₂]
      rfl
  obtain ⟨ψ, hψ, hu⟩ := exists_extension_firstTensor hX K.ι hres i φ _ compat
  let w₀ : B ⟶ X.slice.obj (op ⦋p + r + l⦌) := readHom ψ
  have hw : i ≫ w₀ = u ≫ chainι _ := by
    rw [← readHom_firstTensorMap_left, hu, readHom_spreadHom]
  -- on either interval it is the given chain
  have part : ∀ {a : ℕ} (θ : (⦋a⦌ : SimplexCategory) ⟶ ⦋p + r + l⦌)
      (v : B ⟶ X.slice.obj (op ⦋a⦌)),
      (∀ {d : SimplexCategory} (g : d ⟶ ⦋a⦌),
        SSet.stdSimplex.objEquiv.symm (g ≫ θ) ∈ K.obj (op d)) →
      (∀ (j : (MultiSimplex (n + 1))ᵒᵖ) (m)
        (z : (B.obj ((MultiSimplex.omitFirst n).op.obj j)).obj m) (g : j.unop 0 ⟶ ⦋a⦌)
        (hg : SSet.stdSimplex.objEquiv.symm (g ≫ θ) ∈ K.obj (op (j.unop 0))),
        (φ.app j).app m (show ((firstTensor B (K : SSet.{0})).obj j).obj m from (z, ⟨_, hg⟩)) =
          ((spreadHom v).app j).app m (z, SSet.stdSimplex.objEquiv.symm g)) →
      w₀ ≫ X.slice.map θ.op = v := fun {a} θ v hθ hval ↦ by
    rw [← readHom_firstTensorMap_right, ← readHom_spreadHom v]
    refine congrArg readHom (NatTrans.ext (funext fun j ↦ SSet.hom_ext fun m ↦
      ConcreteCategory.hom_ext _ _ fun z ↦ ?_))
    refine Eq.trans ?_ (hval j m z.1 (SSet.stdSimplex.objEquiv z.2) (hθ _))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hψ j) m)
      (show ((firstTensor B (K : SSet.{0})).obj j).obj m from
        (z.1, ⟨_, hθ (SSet.stdSimplex.objEquiv z.2)⟩)))
  have hfront : w₀ ≫ X.slice.map (frontPart p r l).op = v₁ ≫ chainι _ := by
    refine part _ _ (fun g ↦ (SimplicialSpace.mem_intervalsPart_iff _).2 (Or.inl fun t ↦ ?_))
      fun j m z g hg ↦ ?_
    · change 0 + _ ≤ p + r
      have := (g.toOrderHom t).isLt
      simp only [SimplexCategory.len_mk] at this ⊢
      omega
    · refine ((hφ _ _ _).1 ((mem₁ _).2 fun t ↦ ?_)).trans
        ((spread_eq _ ρ₁ j z (g ≫ frontPart p r l)).trans ?_)
      swap
      · refine congrArg (fun q ↦ ((spreadHom (v₁ ≫ chainι _)).app j).app m
          (z, SSet.stdSimplex.objEquiv.symm q)) ?_
        ext t
        have : (g.toOrderHom t : ℕ) < p + r + 1 := (g.toOrderHom t).isLt
        change min (0 + (g.toOrderHom t : ℕ)) (p + r) = (g.toOrderHom t : ℕ)
        omega
      · change 0 + _ ≤ p + r
        have := (g.toOrderHom t).isLt
        simp only [SimplexCategory.len_mk] at this ⊢
        omega
  have hback : w₀ ≫ X.slice.map (backPart p r l).op = v₂ ≫ chainι _ := by
    refine part _ _ (fun g ↦ (SimplicialSpace.mem_intervalsPart_iff _).2 (Or.inr fun t ↦
      Nat.le_add_right p _)) fun j m z g hg ↦ ?_
    refine ((hφ _ _ _).2 ((mem₂ _).2 fun t ↦ ?_)).trans
      ((spread_eq _ ρ₂ j z (g ≫ backPart p r l)).trans ?_)
    · exact Nat.le_add_right p _
    refine congrArg (fun q ↦ ((spreadHom (v₂ ≫ chainι _)).app j).app m
      (z, SSet.stdSimplex.objEquiv.symm q)) ?_
    ext t
    change p + (g.toOrderHom t : ℕ) - p = (g.toOrderHom t : ℕ)
    omega
  -- so its vertices are the given objects
  let w : B ⟶ chainSpace (a := ⦋p + r + l⦌) x :=
    { app := fun k ↦ SSet.Subcomplex.lift (w₀.app k) (by
        rintro m _ ⟨z, rfl⟩ q
        by_cases hq : q.val ≤ p + r
        · have e : SimplexCategory.const ⦋0⦌ ⦋p + r + l⦌ q = SimplexCategory.const ⦋0⦌ ⦋p + r⦌
              ⟨q.val, Nat.lt_succ_of_le hq⟩ ≫ frontPart p r l := by
            ext t; exact (Nat.zero_add _).symm
          rw [e, op_comp, X.slice.map_comp]
          refine Set.mem_of_eq_of_mem (congrArg (((X.slice.map _).app (op k.unop)).app m)
            (ConcreteCategory.congr_hom
              (NatTrans.congr_app (NatTrans.congr_app hfront k) m) z)) ?_
          have hqe : (frontPart p r l).toOrderHom ⟨q.val, Nat.lt_succ_of_le hq⟩ = q :=
            Fin.ext (Nat.zero_add _)
          have := ((v₁.app k).app m z).2 ⟨q.val, Nat.lt_succ_of_le hq⟩
          rwa [Function.comp_apply, hqe] at this
        · have hq' : q.val - p < r + l + 1 := by
            have : q.val < p + r + l + 1 := q.isLt
            omega
          have e : SimplexCategory.const ⦋0⦌ ⦋p + r + l⦌ q = SimplexCategory.const ⦋0⦌ ⦋r + l⦌
              ⟨q.val - p, hq'⟩ ≫ backPart p r l := by
            ext t; change q.val = p + (q.val - p); omega
          rw [e, op_comp, X.slice.map_comp]
          refine Set.mem_of_eq_of_mem (congrArg (((X.slice.map _).app (op k.unop)).app m)
            (ConcreteCategory.congr_hom
              (NatTrans.congr_app (NatTrans.congr_app hback k) m) z)) ?_
          have hqe : (backPart p r l).toOrderHom ⟨q.val - p, hq'⟩ = q :=
            Fin.ext (show p + (q.val - p) = q.val by omega)
          have := ((v₂.app k).app m z).2 ⟨q.val - p, hq'⟩
          rwa [Function.comp_apply, hqe] at this)
      naturality := fun k k' g ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (w₀.naturality g) m) z) }
  have hwι : w ≫ chainι x = w₀ := rfl
  refine ⟨w, (cancel_mono (chainι x)).1 ?_, (cancel_mono (chainι _)).1 ?_,
    (cancel_mono (chainι _)).1 ?_⟩
  · rw [Category.assoc, hwι, hw]
  · rw [Category.assoc, chainRestrict_ι, reassoc_of% hwι, hfront]
  · rw [Category.assoc, chainRestrict_ι, reassoc_of% hwι, hback]

end MultiSimplicialSpace

end Canon
