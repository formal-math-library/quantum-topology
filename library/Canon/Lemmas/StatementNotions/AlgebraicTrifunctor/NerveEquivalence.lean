/-
Trifunctors out of the Segal nerve of a tricategory.
-/
import Canon.Lemmas.StatementNotions.AlgebraicTrifunctor.Complete
import Canon.Lemmas.StatementNotions.AlgebraicTrifunctor.ImageEnds
import Canon.Lemmas.StatementNotions.AlgebraicTrifunctor.Simplices
import Canon.Lemmas.StatementNotions.SegalNerve.LabelledNerve

/-!
# Trifunctors out of the Segal nerve of a tricategory

A trifunctor of Gordon, Power and Street gives one out of the Segal nerve of its source, which sends
a string of arrows to its image. Up to equivalence, these are all the trifunctors out of the nerve.

* `StatementNotions.AlgebraicTrifunctor.NerveEquivalence`: equivalences with the trifunctor that one
  of Gordon, Power and Street gives.
* `StatementNotions.AlgebraicTrifunctor.exists_nerveEquivalence`: every trifunctor out of the Segal
  nerve has such an equivalence.
-/

universe w v u x w' v' u' x'

noncomputable section

open CategoryTheory AlgebraicTricategory Opposite CobordismLurie
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.SegalTricategory.CoherentString

variable {S : AlgebraicTricategory.{w, v, u, x}}

/-- The strings of two arrows are the pairs of composable arrows, up to biequivalence. -/
theorem isBiequivalence_edges (v : Fin 3 → S.Obj) (h₀₁ : (0 : Fin 3) ≤ 1) (h₁₂ : (1 : Fin 3) ≤ 2) :
    (pairing (edge ⟨2, v⟩ h₀₁) (edge ⟨2, v⟩ h₁₂)).IsBiequivalence := by
  refine ⟨fun b => ?_, fun σ σ' => ?_⟩
  · obtain ⟨σ, hσ⟩ := exists_string (v := v) fun i => match i with
      | 0 => b.1
      | 1 => b.2
    obtain ⟨f₀, g₀, ⟨u₀⟩, ⟨c₀⟩⟩ := hσ 0
    obtain ⟨f₁, g₁, ⟨u₁⟩, ⟨c₁⟩⟩ := hσ 1
    exact ⟨σ, ⟨.mkOfAdjointifyCounit (f := f₀ ×ₘ f₁) (g := g₀ ×ₘ g₁) (.prod u₀ u₁) (.prod c₀ c₁)⟩⟩
  · have hF := isEquivalence_spine (v := v) σ σ'
    exact {
      faithful := ⟨fun e => hF.faithful.map_injective <| funext fun i => match i with
        | 0 => congrArg (·.1) e
        | 1 => congrArg (·.2) e⟩
      full := ⟨fun m =>
        let ⟨η, hη⟩ := hF.full.map_surjective fun i => match i with
          | 0 => m.1
          | 1 => m.2
        ⟨η, Prod.ext (congrFun hη 0) (congrFun hη 1)⟩⟩
      essSurj := ⟨fun y =>
        let ⟨f, ⟨e⟩⟩ := hF.essSurj.mem_essImage fun i => match i with
          | 0 => y.1
          | 1 => y.2
        ⟨f, ⟨.prod (Pi.isoApp e 0) (Pi.isoApp e 1)⟩⟩⟩ }

/-- The strings on one vertex form a point, up to biequivalence. -/
theorem isBiequivalence_vertex (v : Fin 1 → S.Obj) :
    ((Bicategory.Prod.sectL ((segalNerve S).obj (op ⟨0, v⟩)) pt).toPseudofunctor.comp
      (Bicategory.Prod.snd _ _).toPseudofunctor).IsBiequivalence := by
  obtain ⟨a, rfl⟩ : ∃ a, v = (LabelledSimplex.point a).vert :=
    ⟨v 0, funext fun i => match i with | 0 => rfl⟩
  exact isBiequivalence_point isSegal_segalNerve a

end StatementNotions.SegalTricategory.CoherentString

namespace StatementNotions.AlgebraicTrifunctor

open SegalTricategory
open SegalTricategory.CoherentString (edge edge_restrict edgeComposite edgeComposite_restrict
  edgeUnit edgeUnit_restrict isBiequivalence_edges isBiequivalence_vertex toArrowString coherent)

variable {S : AlgebraicTricategory.{w, v, u, x}} {T : AlgebraicTricategory.{w', v', u', x'}}

/-- Three squares over a comparison of composites, with the other brackets. -/
theorem pasteNat_comm {B : Type*} [Bicategory B] {a a' b b' c c' d d' : B} {u : a ⟶ a'} {t : b ⟶ b'}
    {r : c ⟶ c'} {q : d ⟶ d'} {χ : a ⟶ b} {χ' : a' ⟶ b'} {m : b ⟶ c} {m' : b' ⟶ c'} {k : c ⟶ d}
    {k' : c' ⟶ d'} {x : a ⟶ d} {x' : a' ⟶ d'} {X : u ≫ χ' ≅ χ ≫ t} {Y : t ≫ m' ≅ m ≫ r}
    {Z : r ≫ k' ≅ k ≫ q} {V : u ≫ x' ≅ x ≫ q} {e : χ ≫ m ≫ k ≅ x} {e' : χ' ≫ m' ≫ k' ≅ x'}
    (h : u ◁ e'.hom ≫ V.hom = (pasteNat X (pasteNat Y Z)).hom ≫ e.hom ▷ q) :
    u ◁ (α_ χ' m' k' ≪≫ e').hom ≫ V.hom =
      (pasteNat (pasteNat X Y) Z).hom ≫ (α_ χ m k ≪≫ e).hom ▷ q := by
  rw [Iso.trans_hom, Iso.trans_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc, h]
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The component of an isomorphism of transformations. -/
def isoApp {A B : Type*} [Bicategory A] [Bicategory B] {P Q : A ⥤ᵖ B} {η θ : P ⟶ Q} (e : η ≅ θ)
    (a : A) : η.app a ≅ θ.app a where
  hom := e.hom.as.app a
  inv := e.inv.as.app a
  hom_inv_id := congrArg (fun m => m.as.app a) e.hom_inv_id
  inv_hom_id := congrArg (fun m => m.as.app a) e.inv_hom_id

section Nerve

variable {obj : S.Obj → T.Obj} (G : AlgebraicTrifunctor S T obj) (s : LabelledSimplex S.Obj)
  {i j k : Fin (s.len + 1)}

/-- The arrows of the trifunctor on the Segal nerve that `G` gives. -/
def nerveHom (ij : i ≤ j) :
    (segalNerve S).obj (op s) ⥤ᵖ T.Hom (obj (s.vert i)) (obj (s.vert j)) :=
  ((evaluation S).comp G).hom s ij

/-- Their comparisons of composites. -/
def nerveComposite (ij : i ≤ j) (jk : j ≤ k) :
    Trifunctor.tensor (G.nerveHom s ij) (G.nerveHom s jk) ⟶ G.nerveHom s (ij.trans jk) :=
  (((evaluation S).comp G).χ s ij jk).hom

/-- Their comparisons of identities. -/
def nerveIdentity (i : Fin (s.len + 1)) :
    Trifunctor.identity _ (obj (s.vert i)) ⟶ G.nerveHom s (le_refl i) :=
  (((evaluation S).comp G).ι s i).hom

end Nerve

/-- An equivalence of the trifunctor on the Segal nerve of `S` that `G` gives with `Φ`, which is the
identity at the objects: on the arrows there are equivalences, and they respect composites and
identities, with the constraints of the two trifunctors. -/
structure NerveEquivalence (Φ : Trifunctor (segalNerve S) T) (G : AlgebraicTrifunctor S T Φ.obj)
    where
  /-- The equivalences of the arrows. -/
  arr (s : LabelledSimplex S.Obj) {i j : Fin (s.len + 1)} (ij : i ≤ j) :
    G.nerveHom s ij ⟶ Φ.hom s ij
  isEquivalence_arr (s : LabelledSimplex S.Obj) {i j : Fin (s.len + 1)} (ij : i ≤ j)
    (τ : (segalNerve S).obj (op s)) : Bicategory.IsEquivalence ((arr s ij).app τ)
  arr_restrict (s : LabelledSimplex S.Obj) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    {i j : Fin (m + 1)} (ij : i ≤ j) :
    (arr ⟨m, s.vert ∘ θ⟩ ij).preWhisker (Trifunctor.restrict _ s θ) ≍ arr s (θ.monotone ij)
  /-- The comparisons of composites. -/
  comp (s : LabelledSimplex S.Obj) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    G.nerveComposite s ij jk ≫ arr s (ij.trans jk) ≅
      tensorMap (arr s ij) (arr s jk) ≫ (Φ.χ s ij jk).hom
  comp_restrict (s : LabelledSimplex S.Obj) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    {i j k : Fin (m + 1)} (ij : i ≤ j) (jk : j ≤ k) (τ : (segalNerve S).obj (op s)) :
    isoApp (comp ⟨m, s.vert ∘ θ⟩ ij jk) ((Trifunctor.restrict _ s θ).obj τ) ≍
      isoApp (comp s (θ.monotone ij) (θ.monotone jk)) τ
  /-- The comparisons of identities. -/
  unit (s : LabelledSimplex S.Obj) (i : Fin (s.len + 1)) :
    G.nerveIdentity s i ≫ arr s (le_refl i) ≅ (Φ.ι s i).hom
  unit_restrict (s : LabelledSimplex S.Obj) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    (i : Fin (m + 1)) (τ : (segalNerve S).obj (op s)) :
    isoApp (unit ⟨m, s.vert ∘ θ⟩ i) ((Trifunctor.restrict _ s θ).obj τ) ≍ isoApp (unit s (θ i)) τ
  /-- They respect the comparisons with the associator. -/
  assoc (s : LabelledSimplex S.Obj) {i j k l : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
    (kl : k ≤ l) (τ : (segalNerve S).obj (op s)) :
    TriangleComm
      (compTri ((Φ.string s τ).assoc ij jk kl ((arr s ij).app τ) ((arr s jk).app τ)
          ((arr s kl).app τ))
        (compTri (tensorTri ((Φ.string s τ).χ ij (jk.trans kl)) (λ_ ((arr s ij).app τ))
          (isoApp (comp s jk kl) τ)) (isoApp (comp s ij (jk.trans kl)) τ)))
      (compTri (tensorTri ((Φ.string s τ).χ (ij.trans jk) kl) (isoApp (comp s ij jk) τ)
        (λ_ ((arr s kl).app τ))) (isoApp (comp s (ij.trans jk) kl) τ))
      (((evaluation S).comp G).ω s ij jk kl τ).hom
  /-- They respect the comparisons with the left unitor. -/
  left (s : LabelledSimplex S.Obj) {i j : Fin (s.len + 1)} (ij : i ≤ j)
    (τ : (segalNerve S).obj (op s)) :
    TriangleComm
      (compTri (tensorTri ((Φ.string s τ).χ le_rfl ij) (isoApp (unit s i) τ)
        (λ_ ((arr s ij).app τ))) (isoApp (comp s (le_refl i) ij) τ))
      (leftTri T.leftUnitor ((Φ.string s τ).γ ij) ((arr s ij).app τ))
      (((evaluation S).comp G).γ s ij τ).hom
  /-- They respect the comparisons with the right unitor. -/
  right (s : LabelledSimplex S.Obj) {i j : Fin (s.len + 1)} (ij : i ≤ j)
    (τ : (segalNerve S).obj (op s)) :
    TriangleComm
      (compTri (tensorTri ((Φ.string s τ).χ ij le_rfl) (λ_ ((arr s ij).app τ))
        (isoApp (unit s j) τ)) (isoApp (comp s ij (le_refl j)) τ))
      (rightTri T.rightUnitor ((Φ.string s τ).δ ij) ((arr s ij).app τ))
      (((evaluation S).comp G).δ s ij τ).hom

/-- Pseudofunctors on the arrows belong to a trifunctor in the sense of Gordon, Power and Street if
they are equivalent to those of a trifunctor out of the Segal nerve. -/
theorem exists_nerveEquivalence_hom_eq (Φ : Trifunctor (segalNerve S) T)
    {F : ∀ a b, S.Hom a b ⥤ᵖ T.Hom (Φ.obj a) (Φ.obj b)}
    (e : ∀ v : Fin 2 → S.Obj, Bicategory.Equivalence
      ((edge ⟨1, v⟩ (i := 0) (j := 1) (Fin.zero_le 1)).comp (F (v 0) (v 1)))
      (Φ.hom ⟨1, v⟩ (i := 0) (j := 1) (Fin.zero_le 1))) :
    ∃ G : AlgebraicTrifunctor S T Φ.obj, G.hom = F ∧ Nonempty (NerveEquivalence Φ G) := by
  have h₀₁ : (0 : Fin 3) ≤ 1 := by decide
  have h₁₂ : (1 : Fin 3) ≤ 2 := by decide
  obtain ⟨p, hp, p_restrict⟩ := exists_edges (F := F) (E := fun s _ _ ij => edge s ij)
    (fun s _ θ _ _ ij => edge_restrict s θ ij) (E' := fun s _ _ ij => Φ.hom s ij) Φ.hom_restrict
    (h₀₁ := Fin.zero_le 1) (fun v => (e v).hom) fun v τ => isEquivalence_hom_app (e v) τ
  obtain ⟨χ, hχ⟩ := exists_of_vec₃ (O := S.Obj)
    (X := fun a b c => Bicategory.Equivalence ((prodMap (F a b) (F b c)).comp
      (T.comp (Φ.obj a) (Φ.obj b) (Φ.obj c))) ((S.comp a b c).comp (F a c)))
    (P := fun v χ => ∃ ξ : ∀ τ, CompositeCell χ.hom (edgeComposite ⟨2, v⟩ h₀₁ h₁₂).hom
      (Φ.χ ⟨2, v⟩ h₀₁ h₁₂).hom (p ⟨2, v⟩ h₀₁) (p ⟨2, v⟩ h₁₂) (p ⟨2, v⟩ (h₀₁.trans h₁₂)) τ,
      CompositeNatural ξ) fun v =>
    exists_composites (isBiequivalence_edges v h₀₁ h₁₂) (edgeComposite ⟨2, v⟩ h₀₁ h₁₂).hom
      (Φ.χ ⟨2, v⟩ h₀₁ h₁₂).hom (p ⟨2, v⟩ h₀₁) (p ⟨2, v⟩ h₁₂) (p ⟨2, v⟩ (h₀₁.trans h₁₂))
      (isEquivalence_hom_app _) (isEquivalence_hom_app _) (hp _ _) (hp _ _) (hp _ _)
  choose ξ₀ hξ₀ using hχ
  obtain ⟨ι, hι⟩ := exists_of_vec₁ (O := S.Obj)
    (X := fun a => Bicategory.Equivalence (T.id (Φ.obj a)) ((S.id a).comp (F a a)))
    (P := fun v ι => ∃ κ : ∀ τ, IdentityCell ι.hom (edgeUnit ⟨0, v⟩ 0).hom (Φ.ι ⟨0, v⟩ 0).hom
      (p ⟨0, v⟩ (le_refl 0)) τ, IdentityNatural κ) fun v =>
    exists_identities (isBiequivalence_vertex v) (edgeUnit ⟨0, v⟩ 0).hom (Φ.ι ⟨0, v⟩ 0).hom
      (p ⟨0, v⟩ (le_refl 0)) (isEquivalence_hom_app _) (isEquivalence_hom_app _)
      (hp _ _)
  choose κ₀ hκ₀ using hι
  obtain ⟨ξ, hξ, ξ_restrict⟩ := exists_compositeCells (F := F) (E := fun s _ _ ij => edge s ij)
    (fun s _ θ _ _ ij => edge_restrict s θ ij) (E' := fun s _ _ ij => Φ.hom s ij) Φ.hom_restrict
    p_restrict (c := fun s _ _ _ ij jk => (edgeComposite s ij jk).hom)
    (fun s _ θ _ _ _ ij jk => edgeComposite_restrict s θ ij jk)
    (c' := fun s _ _ _ ij jk => (Φ.χ s ij jk).hom) Φ.χ_hom_restrict
    (χ := fun a b c => (χ a b c).hom) hξ₀
  obtain ⟨κ, hκ, κ_restrict⟩ := exists_identityCells (F := F) (E := fun s _ _ ij => edge s ij)
    (fun s _ θ _ _ ij => edge_restrict s θ ij) (E' := fun s _ _ ij => Φ.hom s ij) Φ.hom_restrict
    p_restrict (e := fun s i => (edgeUnit s i).hom) (fun s _ θ i => edgeUnit_restrict s θ i)
    (e' := fun s i => (Φ.ι s i).hom) Φ.ι_hom_restrict (ι := fun a => (ι a).hom) hκ₀
  let pair (s : LabelledSimplex S.Obj) (τ : (segalNerve S).obj (op s)) :
      StringPair (fun a b c => (χ a b c).hom) (fun a => (ι a).hom) s.vert :=
    { source := toArrowString τ
      target := Φ.string s τ
      comparison :=
        { app ij := (p s ij).app τ
          χ ij jk := ξ s ij jk τ
          ι i := κ s i τ } }
  have pair_restrict (s : LabelledSimplex S.Obj) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
      (τ : (segalNerve S).obj (op s)) :
      pair ⟨m, s.vert ∘ θ⟩ ((Trifunctor.restrict (segalNerve S) s θ).obj τ) =
        (pair s τ).comap θ :=
    StringPair.ext_heq rfl (Φ.string_restrict s θ τ)
      (fun ij => Trifunctor.strongTrans_app_heq ((comp_assoc _ _ _).trans
        (congrArg (fun X => X.comp (F _ _)) (edge_restrict s θ ij))) (Φ.hom_restrict s θ ij)
        (p_restrict s θ ij) τ) (fun ij jk => ξ_restrict s θ ij jk τ) fun i => κ_restrict s θ i τ
  have complete : IsComplete fun n v => Set.range (pair ⟨n, v⟩) := by
    refine ⟨?_, ?_, fun {n v} f => ?_, ?_⟩
    · rintro m n v θ _ ⟨τ, rfl⟩
      exact ⟨_, pair_restrict ⟨n, v⟩ θ τ⟩
    · rintro n v _ ⟨τ, rfl⟩ i j ij
      exact hp ⟨n, v⟩ ij τ
    · obtain ⟨τ, hτ⟩ := CoherentString.exists_string f
      refine ⟨_, ⟨τ, rfl⟩, fun i => ?_⟩
      obtain ⟨g, k, u, c⟩ := hτ i
      exact ⟨k, g, c.map Iso.symm, u.map Iso.symm⟩
    · rintro n v _ _ ⟨τ, rfl⟩ ⟨τ', rfl⟩ q
      obtain ⟨g, ⟨k⟩⟩ := (CoherentString.isEquivalence_spine τ τ').essSurj.mem_essImage q
      let N := Φ.stringMap ⟨n, v⟩ g
      exact ⟨{
          source := ArrowString.Over.toMap g
          target := N.app
          comp := N.χ
          unit := N.ι
          app ij := (p ⟨n, v⟩ ij).naturality g
          χ_comm ij jk := hξ ⟨n, v⟩ ij jk g
          ι_comm i := hκ ⟨n, v⟩ i g },
        { assoc ij jk kl _ _ _ _ _ _ _ _ _ i j k := N.assoc_isPush i j k
          left ij _ _ _ j := N.left_isPush j
          right ij _ _ _ j := N.right_isPush j }, fun i => ⟨Pi.isoApp k i⟩⟩
  obtain ⟨ω, γ, δ, ⟨hω, hγ, hδ, h₁, h₂⟩, over⟩ := complete.exists_cells
    (by rintro n v _ ⟨τ, rfl⟩; exact (coherent τ).pentagonator)
    (by rintro n v _ ⟨τ, rfl⟩; exact Φ.pentagonatorOver ⟨n, v⟩ τ)
    (by rintro n v _ ⟨τ, rfl⟩; exact (coherent τ).middleUnit)
    (by rintro n v _ ⟨τ, rfl⟩; exact Φ.middleUnitOver ⟨n, v⟩ τ)
  let G : AlgebraicTrifunctor S T Φ.obj :=
    { hom := F, χ := χ, ι := ι, ω := ω, ω_naturality := hω, γ := γ, γ_naturality := hγ, δ := δ
      δ_naturality := hδ, hta1 := h₁, hta2 := h₂ }
  let M (s : LabelledSimplex S.Obj) (τ : (segalNerve S).obj (op s)) :
      (G.imageString (toArrowString τ)).Over (Φ.string s τ) :=
    have h := over s.len s.vert (pair s τ) ⟨τ, rfl⟩
    Comparison.imageOver (G := G) (c := (pair s τ).comparison) h.1 h.2.1 h.2.2
  exact ⟨G, rfl, ⟨{
    arr := fun s _ _ ij => p s ij
    isEquivalence_arr := fun s _ _ ij τ => hp s ij τ
    arr_restrict := fun s _ θ _ _ ij => p_restrict s θ ij
    comp := fun s _ _ _ ij jk => Pseudofunctor.StrongTrans.isoMk (fun τ => (M s τ).χ ij jk)
      fun g => pasteNat_comm (hξ s ij jk g)
    comp_restrict := fun s _ θ _ _ _ ij jk τ => congr_arg_heq
      (fun P : StringPair G.comp G.unit (s.vert ∘ θ) => α_ _ _ _ ≪≫ P.comparison.χ ij jk)
      (pair_restrict s θ τ)
    unit := fun s i => Pseudofunctor.StrongTrans.isoMk (fun τ => (M s τ).ι i)
      fun g => pasteNat_comm (hκ s i g)
    unit_restrict := fun s _ θ i τ => congr_arg_heq
      (fun P : StringPair G.comp G.unit (s.vert ∘ θ) => α_ _ _ _ ≪≫ P.comparison.ι i)
      (pair_restrict s θ τ)
    assoc := fun s _ _ _ _ ij jk kl τ => (M s τ).ω ij jk kl
    left := fun s _ _ ij τ => (M s τ).γ ij
    right := fun s _ _ ij τ => (M s τ).δ ij }⟩⟩

/-- **The trifunctors out of the Segal nerve of a tricategory are those of Gordon, Power and
Street**, up to equivalence. -/
theorem exists_nerveEquivalence (Φ : Trifunctor (segalNerve S) T) :
    ∃ G : AlgebraicTrifunctor S T Φ.obj, Nonempty (NerveEquivalence Φ G) := by
  obtain ⟨F, e⟩ := exists_of_vec₂ (O := S.Obj)
    (X := fun a b => S.Hom a b ⥤ᵖ T.Hom (Φ.obj a) (Φ.obj b))
    (P := fun v F => Nonempty (Bicategory.Equivalence
      ((edge ⟨1, v⟩ (i := 0) (j := 1) (Fin.zero_le 1)).comp F)
      (Φ.hom ⟨1, v⟩ (i := 0) (j := 1) (Fin.zero_le 1)))) fun v => by
    obtain ⟨F, p, hp⟩ := (CoherentString.isBiequivalence_arrow v).exists_extension
      (Φ.hom ⟨1, v⟩ (i := 0) (j := 1) (Fin.zero_le 1))
    exact ⟨F, ⟨equivalenceOf p (Pseudofunctor.StrongTrans.isEquivalence_of_app _ hp)⟩⟩
  obtain ⟨G, -, h⟩ := exists_nerveEquivalence_hom_eq Φ fun v => (e v).some
  exact ⟨G, h⟩

end StatementNotions.AlgebraicTrifunctor
