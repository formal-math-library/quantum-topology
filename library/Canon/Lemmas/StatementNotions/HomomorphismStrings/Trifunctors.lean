/-
Monoidal homomorphisms from trifunctors.
-/
import Canon.Lemmas.Bicategory.ProductBiequivalence
import Canon.Lemmas.StatementNotions.HomomorphismStrings.Comparisons

/-!
# Monoidal homomorphisms from trifunctors

Let trifunctors from one Segal diagram of bicategories to two monoidal bicategories be given. On
arrows, let the second one be the first one followed by a pseudofunctor `F`. If the first one is a
biequivalence on arrows, then `F` belongs to a monoidal homomorphism.

* `StatementNotions.HomomorphismStrings.exists_homomorphism`
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w v u w' v' u'

noncomputable section

open CategoryTheory Bicategory TensorComparison Opposite CobordismLurie
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

/-- The composite of two biequivalences is a biequivalence. -/
theorem CategoryTheory.Pseudofunctor.IsBiequivalence.comp {A : Type u₁} [Bicategory.{w₁, v₁} A]
    {B : Type u₂} [Bicategory.{w₂, v₂} B] {C : Type u₃} [Bicategory.{w₃, v₃} C] {F : A ⥤ᵖ B}
    {G : B ⥤ᵖ C} (hF : F.IsBiequivalence) (hG : G.IsBiequivalence) :
    (F.comp G).IsBiequivalence := by
  refine ⟨fun c => ?_, fun a b => ?_⟩
  · obtain ⟨b, ⟨e⟩⟩ := hG.1 c
    obtain ⟨a, ⟨e'⟩⟩ := hF.1 b
    obtain ⟨f, ⟨u⟩, ⟨k⟩⟩ := (StatementNotions.HomomorphismStrings.isEquivalence_map G
      ⟨e'.inv, ⟨e'.unit⟩, ⟨e'.counit⟩⟩).comp ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
    exact ⟨a, ⟨.mkOfAdjointifyCounit u k⟩⟩
  · have := hF.2 a b
    have := hG.2 (F.obj a) (F.obj b)
    exact inferInstanceAs (F.mapFunctor a b ⋙ G.mapFunctor (F.obj a) (F.obj b)).IsEquivalence

namespace StatementNotions.HomomorphismStrings

open Trifunctor hiding edge image

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u} [Bicategory.{w, v} B]
  {M : MonoidalBicategory A} {M' : MonoidalBicategory B} {F : A ⥤ᵖ B}
  {D : (LabelledSimplex PUnit.{1})ᵒᵖ ⥤ Bicat.{w', v', u'}}

section Segal

variable (hD : IsSegal D)
  {G : ∀ (t : LabelledSimplex PUnit.{1}) {i j : Fin (t.len + 1)} (_ : i ≤ j), D.obj (op t) ⥤ᵖ A}
  (hG : ∀ (t : LabelledSimplex PUnit.{1}) {m : ℕ} (θ : Fin (m + 1) →o Fin (t.len + 1))
    {i j : Fin (m + 1)} (ij : i ≤ j),
    (restrict D t θ).comp (G ⟨m, t.vert ∘ θ⟩ ij) = G t (θ.monotone ij))
  (h : (G ⟨1, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (Fin.zero_le 1)).IsBiequivalence)

include hG in
/-- The arrow between two successive vertices of a string. -/
theorem restrict_comp_succ {n : ℕ} (i : Fin n) :
    (restrict D ⟨n, fun _ => ⟨⟩⟩ (SimplexCategory.mkOfSucc i).toOrderHom).comp
      (G ⟨1, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (Fin.zero_le 1)) =
        G ⟨n, fun _ => ⟨⟩⟩ i.castSucc_le_succ :=
  hG ⟨n, fun _ => ⟨⟩⟩ (SimplexCategory.mkOfSucc i).toOrderHom (i := 0) (j := 1) (Fin.zero_le 1)

include hD hG h

/-- Objects are those of a string, up to equivalence. -/
theorem exists_objects {n : ℕ} (X : Fin n → A) : ∃ τ : D.obj (op ⟨n, fun _ => ⟨⟩⟩), ∀ i,
    ∃ x : X i ⟶ (G ⟨n, fun _ => ⟨⟩⟩ i.castSucc_le_succ).obj τ, Bicategory.IsEquivalence x := by
  choose a e using fun i => h.1 (X i)
  obtain ⟨τ, hτ⟩ := (hD ⟨n, fun _ => ⟨⟩⟩).2 a
  refine ⟨τ, fun i => ?_⟩
  obtain ⟨f, g, ⟨u⟩, ⟨c⟩⟩ := hτ i
  have key : ∃ x : X i ⟶ ((restrict D ⟨n, fun _ => ⟨⟩⟩ (SimplexCategory.mkOfSucc i).toOrderHom).comp
      (G ⟨1, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (Fin.zero_le 1))).obj τ, Bicategory.IsEquivalence x :=
    ⟨_, Bicategory.IsEquivalence.comp
      ⟨(e i).some.hom, ⟨(e i).some.counit.symm⟩, ⟨(e i).some.unit.symm⟩⟩
      (isEquivalence_map (G ⟨1, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (Fin.zero_le 1))
        ⟨f, ⟨c.symm⟩, ⟨u.symm⟩⟩)⟩
  rwa [restrict_comp_succ hG i] at key

/-- 1-cells are those of a map of strings, up to isomorphism. -/
theorem exists_maps {n : ℕ} {τ τ' : D.obj (op ⟨n, fun _ => ⟨⟩⟩)}
    (p : ∀ i : Fin n, (G ⟨n, fun _ => ⟨⟩⟩ i.castSucc_le_succ).obj τ ⟶
      (G ⟨n, fun _ => ⟨⟩⟩ i.castSucc_le_succ).obj τ') :
    ∃ g : τ ⟶ τ', ∀ i, Nonempty ((G ⟨n, fun _ => ⟨⟩⟩ i.castSucc_le_succ).map g ≅ p i) := by
  have key {P : D.obj (op ⟨n, fun _ => ⟨⟩⟩) ⥤ᵖ A}
      {R : D.obj (op ⟨n, fun _ => ⟨⟩⟩) ⥤ᵖ D.obj (op ⟨1, fun _ => ⟨⟩⟩)}
      (e : R.comp (G ⟨1, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (Fin.zero_le 1)) = P)
      (p : P.obj τ ⟶ P.obj τ') : ∃ q : R.obj τ ⟶ R.obj τ', ∀ g : τ ⟶ τ',
        Nonempty (R.map g ≅ q) → Nonempty (P.map g ≅ p) := by
    subst e
    obtain ⟨q, ⟨i⟩⟩ := (h.2 (R.obj τ) (R.obj τ')).essSurj.mem_essImage p
    exact ⟨q, fun g ⟨j⟩ => ⟨(G ⟨1, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (Fin.zero_le 1)).map₂Iso j ≪≫ i⟩⟩
  choose q hq using fun i => key (restrict_comp_succ hG i) (p i)
  obtain ⟨g, ⟨j⟩⟩ := ((hD ⟨n, fun _ => ⟨⟩⟩).1 τ τ').essSurj.mem_essImage q
  exact ⟨g, fun i => hq i g ⟨Pi.isoApp j i⟩⟩

/-- A string of two objects is given by these, up to equivalence. -/
theorem isBiequivalence_pairing (h₀₁ : (0 : Fin 3) ≤ 1) (h₁₂ : (1 : Fin 3) ≤ 2) :
    (SegalTricategory.pairing (G ⟨2, fun _ => ⟨⟩⟩ h₀₁)
      (G ⟨2, fun _ => ⟨⟩⟩ h₁₂)).IsBiequivalence := by
  have h₁ := SegalTricategory.isBiequivalence_pairing₂ (SegalTricategory.isProduct_congr
    (hD ⟨2, fun _ => ⟨⟩⟩) (B' := fun i : Fin 2 => match i with
      | 0 => D.obj (op ⟨1, fun _ => ⟨⟩⟩)
      | 1 => D.obj (op ⟨1, fun _ => ⟨⟩⟩))
    (F' := fun i : Fin 2 => match i with
      | 0 => restrict D ⟨2, fun _ => ⟨⟩⟩ (SimplexCategory.mkOfSucc (0 : Fin 2)).toOrderHom
      | 1 => restrict D ⟨2, fun _ => ⟨⟩⟩ (SimplexCategory.mkOfSucc (1 : Fin 2)).toOrderHom)
    fun i => match i with | 0 | 1 => rfl)
  have h₂ := h₁.comp (h.prod h)
  have h₃ := SegalTricategory.pairing_comp_prodMap
    (restrict D ⟨2, fun _ => ⟨⟩⟩ (SimplexCategory.mkOfSucc (0 : Fin 2)).toOrderHom)
    (restrict D ⟨2, fun _ => ⟨⟩⟩ (SimplexCategory.mkOfSucc (1 : Fin 2)).toOrderHom)
    (G ⟨1, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (Fin.zero_le 1))
    (G ⟨1, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (Fin.zero_le 1))
  have h₄ := congrArg₂ SegalTricategory.pairing (restrict_comp_succ hG (0 : Fin 2))
    (restrict_comp_succ hG (1 : Fin 2))
  exact (h₃.trans h₄) ▸ h₂

end Segal

/-- A pseudofunctor `F` belongs to a monoidal homomorphism if a trifunctor acts on arrows as another
one followed by `F`, and this other one is a biequivalence on arrows. -/
theorem exists_homomorphism (E : Trifunctor D (indiscreteTricategory PUnit.{1} M))
    (T : Trifunctor D (indiscreteTricategory PUnit.{1} M'))
    (hT : ∀ (t : LabelledSimplex PUnit.{1}) {i j : Fin (t.len + 1)} (ij : i ≤ j),
      T.edge t ij = (E.edge t ij).comp F)
    (h : (E.edge ⟨1, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (Fin.zero_le 1)).IsBiequivalence) :
    ∃ H : MonoidalHomomorphism M M', H.toPseudofunctor = F := by
  have h₀₁ : (0 : Fin 3) ≤ 1 := by decide
  have h₁₂ : (1 : Fin 3) ≤ 2 := by decide
  have hD := E.segal
  have pT := T.pentagonatorOver
  have mT := T.middleUnitOver
  have rχ := @χ_hom_restrict _ _ _ T
  have rι := @ι_hom_restrict _ _ _ T
  obtain ⟨_, obj, hom, hom_restrict, χT, _, ιT, _, ωT, ωT_nat, ωT_restrict, γT, γT_nat, γT_restrict,
    δT, δT_nat, δT_restrict, _, _⟩ := T
  obtain rfl : @hom = fun t i j ij => (E.edge t ij).comp F := by
    funext t i j ij
    exact hT t ij
  obtain ⟨χ, ξ₀, hξ₀⟩ := exists_comparison (M := M) (M' := M')
    (isBiequivalence_pairing hD (G := fun t _ _ ij => E.edge t ij) E.hom_restrict h h₀₁ h₁₂)
    (E.χ ⟨2, fun _ => ⟨⟩⟩ h₀₁ h₁₂).hom (χT ⟨2, fun _ => ⟨⟩⟩ h₀₁ h₁₂).hom
    (SegalTricategory.isEquivalence_hom_app _) (SegalTricategory.isEquivalence_hom_app _)
  obtain ⟨ι, κ₀, hκ₀⟩ := exists_unitComparison (M := M) (M' := M')
    (SegalTricategory.isBiequivalence_point hD ⟨⟩) (E.ι ⟨0, fun _ => ⟨⟩⟩ 0).hom
    (ιT ⟨0, fun _ => ⟨⟩⟩ 0).hom
    (SegalTricategory.isEquivalence_hom_app _) (SegalTricategory.isEquivalence_hom_app _)
  obtain ⟨ξ, hξ, ξ_restrict⟩ := exists_comparisonCells (G := fun t _ _ ij => E.edge t ij)
    E.hom_restrict (s := fun t _ _ _ ij jk => (E.χ t ij jk).hom) (χ_hom_restrict E)
    (m := fun t _ _ _ ij jk => (χT t ij jk).hom) rχ hξ₀
  obtain ⟨κ, hκ, κ_restrict⟩ := exists_unitCells (G := fun t _ _ ij => E.edge t ij)
    E.hom_restrict (e := fun t i => (E.ι t i).hom) (ι_hom_restrict E)
    (u := fun t i => (ιT t i).hom) rι hκ₀
  let str (t : LabelledSimplex PUnit.{1}) (τ : D.obj (op t)) :
      ImageString χ.hom M.tensorUnit M'.tensorUnit ι.hom t.len :=
    { obj i j ij := (E.edge t ij).obj τ
      s ij jk := (E.χ t ij jk).hom.app τ
      isEquivalence_s ij jk := SegalTricategory.isEquivalence_hom_app _ τ
      e i := (E.ι t i).hom.app τ
      isEquivalence_e i := SegalTricategory.isEquivalence_hom_app _ τ
      m ij jk := (χT t ij jk).hom.app τ
      u i := (ιT t i).hom.app τ
      χ ij jk := ξ t ij jk τ
      ι i := κ t i τ
      ωS ij jk kl := E.ω t ij jk kl τ
      γS ij := E.γ t ij τ
      δS ij := E.δ t ij τ
      ωM ij jk kl := ωT t ij jk kl τ
      γM ij := γT t ij τ
      δM ij := δT t ij τ }
  have str_restrict (t : LabelledSimplex PUnit.{1}) {n : ℕ} (θ : Fin (n + 1) →o Fin (t.len + 1))
      (τ : D.obj (op t)) :
      str ⟨n, t.vert ∘ θ⟩ ((restrict D t θ).obj τ) = (str t τ).comap θ := by
    have hE {i j : Fin (n + 1)} (ij : i ≤ j) := E.hom_restrict t θ ij
    have hT {i j : Fin (n + 1)} (ij : i ≤ j) := hom_restrict t θ ij
    exact ImageString.ext_heq (fun i j ij => congrArg (fun R => R.obj τ) (hE ij))
      (fun ij jk => strongTrans_app_heq (tensor_restrict E.hom_restrict t θ ij jk) (hE _)
        (χ_hom_restrict E t θ ij jk) τ)
      (fun i => strongTrans_app_heq (comp_constantOf _) (hE _) (ι_hom_restrict E t θ i) τ)
      (fun ij jk => strongTrans_app_heq (tensor_restrict (𝒯 := indiscreteTricategory PUnit.{1} M')
        (obj := obj) hom_restrict t θ ij jk) (hT _) (rχ t θ ij jk) τ)
      (fun i => strongTrans_app_heq (comp_constantOf _) (hT _) (rι t θ i) τ)
      (fun ij jk => ξ_restrict t θ ij jk τ) (fun i => κ_restrict t θ i τ)
      (fun ij jk kl => E.ω_restrict t θ ij jk kl τ) (fun ij => E.γ_restrict t θ ij τ)
      (fun ij => E.δ_restrict t θ ij τ) (fun ij jk kl => ωT_restrict t θ ij jk kl τ)
      (fun ij => γT_restrict t θ ij τ) fun ij => δT_restrict t θ ij τ
  have complete : ImageString.IsComplete fun n => Set.range (str ⟨n, fun _ => ⟨⟩⟩) := by
    refine ⟨?_, fun {n} X => ?_, ?_⟩
    · rintro m n θ _ ⟨τ, rfl⟩
      exact ⟨_, str_restrict ⟨n, fun _ => ⟨⟩⟩ θ τ⟩
    · obtain ⟨τ, hτ⟩ := exists_objects hD (G := fun t _ _ ij => E.edge t ij) E.hom_restrict h X
      exact ⟨_, ⟨τ, rfl⟩, hτ⟩
    · rintro n _ _ ⟨τ, rfl⟩ ⟨τ', rfl⟩ p
      obtain ⟨g, hg⟩ := exists_maps hD (G := fun t _ _ ij => E.edge t ij) E.hom_restrict h p
      exact ⟨{
        app ij := (E.edge ⟨n, fun _ => ⟨⟩⟩ ij).map g
        s ij jk := (E.χ ⟨n, fun _ => ⟨⟩⟩ ij jk).hom.naturality g
        e i := (E.ι ⟨n, fun _ => ⟨⟩⟩ i).hom.naturality g
        m ij jk := (χT ⟨n, fun _ => ⟨⟩⟩ ij jk).hom.naturality g
        u i := (ιT ⟨n, fun _ => ⟨⟩⟩ i).hom.naturality g
        χ_comm ij jk := hξ ⟨n, fun _ => ⟨⟩⟩ ij jk g
        ι_comm i := hκ ⟨n, fun _ => ⟨⟩⟩ i g
        ωS_comm ij jk kl := E.ω_naturality ⟨n, fun _ => ⟨⟩⟩ ij jk kl g
        γS_comm ij := E.γ_naturality ⟨n, fun _ => ⟨⟩⟩ ij g
        δS_comm ij := E.δ_naturality ⟨n, fun _ => ⟨⟩⟩ ij g
        ωM_comm ij jk kl := ωT_nat ⟨n, fun _ => ⟨⟩⟩ ij jk kl g
        γM_comm ij := γT_nat ⟨n, fun _ => ⟨⟩⟩ ij g
        δM_comm ij := δT_nat ⟨n, fun _ => ⟨⟩⟩ ij g }, hg⟩
  refine complete.exists_homomorphism ?_ ?_ ?_ ?_
  · rintro n _ ⟨τ, rfl⟩
    exact fun ij jk kl lm _ _ _ _ x y z w => E.pentagonatorOver _ τ ij jk kl lm x y z w
  · rintro n _ ⟨τ, rfl⟩
    exact fun ij jk kl lm _ _ _ _ x y z w => pT _ τ ij jk kl lm x y z w
  · rintro n _ ⟨τ, rfl⟩
    exact fun ij jk _ _ x y => E.middleUnitOver _ τ ij jk x y
  · rintro n _ ⟨τ, rfl⟩
    exact fun ij jk _ _ x y => mT _ τ ij jk x y

end StatementNotions.HomomorphismStrings
