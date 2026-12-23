/-
Every interpretation of the G2 spider agrees with the state model on webs up to gauge.
-/
import Canon.Lemmas.Skein.Spider.G2.Fullness
import Canon.Lemmas.Skein.Spider.G2.SingleRelations
import Canon.Lemmas.WebCategory.FullFaithful
import Canon.Lemmas.WebCategory.Gauge

/-!
# The gauge of an interpretation

The invariants of two and of three strands are multiples of the cup and the vertex, and the
zigzag determines the cap from the cup.  So an interpretation multiplies the pieces of the state
model by scalars `a`, `a⁻¹`, `l`, the bigon forces `l ^ 2 = a ^ 3`, and scaling every strand by
`a / l` removes them.

* `Skein.G2.exists_eq_smul`: one path gives one invariant up to scalars.
* `Skein.G2.exists_pieceScalars`: the scalars of the pieces.
* `Skein.G2.exists_gauge`: isomorphisms of the values commuting with every web.
-/

open CategoryTheory MonoidalCategory QuantumGroup TensorProduct

namespace Skein.G2

open PlanarWebSignature PlanarWebCategory PresentedBicategory

noncomputable section

variable {K : Type} [Field K] (q : Kˣ) [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- When there is a single path every invariant is a multiple of one that does not vanish at
it. -/
theorem exists_eq_smul {k : ℕ} {π : List Label} (hπ : IsReturn k π)
    (huniq : ∀ τ, IsReturn k τ → τ = π)
    (φ ψ : 𝟙_ (Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeG2))) ⟶
      tensorWord (fun _ => G2Fundamental.V q) (strands k))
    (h : invariantPaths q k φ ⟨π, hπ⟩ ≠ 0) : ∃ a : K, ψ = a • φ := by
  refine ⟨invariantPaths q k ψ ⟨π, hπ⟩ / invariantPaths q k φ ⟨π, hπ⟩,
    invariantPaths_injective q k (funext fun ⟨τ, hτ⟩ => ?_)⟩
  obtain rfl := huniq τ hτ
  rw [map_smul, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h]

omit hq in
/-- The path with two steps. -/
theorem isReturn_two : IsReturn 2 [0, 6] ∧ ∀ τ, IsReturn 2 τ → τ = [0, 6] := by
  refine ⟨⟨by simp [Fits, wt, G2Fundamental.weight, Prod.le_def], rfl⟩, fun τ h => ?_⟩
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 h.2
  replace h := h.1
  revert h
  simp only [Fits, Prod.le_def]
  revert a b
  decide +kernel

omit hq in
/-- The path with three steps. -/
theorem isReturn_three : IsReturn 3 [0, 3, 6] ∧ ∀ τ, IsReturn 3 τ → τ = [0, 3, 6] := by
  refine ⟨⟨by simp [Fits, wt, G2Fundamental.weight, Prod.le_def], rfl⟩, fun τ h => ?_⟩
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 h.2
  replace h := h.1
  revert h
  simp only [Fits, Prod.le_def]
  revert a b c
  decide +kernel

/-- The coordinate at a path of the value of a piece. -/
theorem invariantPaths_piece (p : singleSignature.Piece) (hp : p.dom = []) {k : ℕ}
    (hk : p.cod = strands k) (π : {π : List Label // IsReturn k π}) :
    invariantPaths q k ((interpretationFunctor q).map
        (eqToHom (congrArg PlanarWebCategory.mk hp.symm) ≫ pieceMor (singleRelations q) p ≫
          eqToHom (congrArg PlanarWebCategory.mk hk) : (⟨[]⟩ : Spider q) ⟶ ⟨strands k⟩)) π =
      (model q).loc p [] π.1 := by
  have hm : (layer K [] p [] : singleSignature.Diagram K) ∈ webSpan K [] (strands k) :=
    ι_mem_cells ⟨rfl, rfl, by simp [hp], by simp [isDiag_nil_iff, hk]⟩
  have e : (eqToHom (congrArg PlanarWebCategory.mk hp.symm) ≫ pieceMor (singleRelations q) p ≫
      eqToHom (congrArg PlanarWebCategory.mk hk) : (⟨[]⟩ : Spider q) ⟶ ⟨strands k⟩) =
        homMk (layer K [] p []) hm := by
    rw [eqToHom_eq_homMk, eqToHom_eq_homMk]
    exact Hom₂.mk_congr (by simp)
  rw [e]
  refine (congrArg (fun w : List Label →₀ K => w π.1)
    (wordCoord_map q (X := ⟨[]⟩) (Y := ⟨strands k⟩) hm (1 : K))).trans ?_
  change stateOp (model q).loc (layer K [] p []) (Finsupp.single [] 1) π.1 = _
  rw [stateOp_piece, model_loc]

variable {q} (Φ : SpiderFunctor q singleSignature)

/-- The identifications of the values on a strand. -/
def strandComparison (c : singleSignature.Colour) :
    Φ.functor.obj (ofColour (singleRelations q) c) ≅
      (interpretationFunctor q).obj (ofColour (singleRelations q) c) :=
  Φ.strandIso c ≪≫ (ρ_ (G2Fundamental.V q)).symm

/-- The scalars of the pieces for given values on the cup and on the vertex. -/
def pieceScalar (a l : K) : singleSignature.Piece → K
  | .cup _ => a
  | .cap _ => a⁻¹
  | .vertex _ => l

variable [(interpretationFunctor q).Full] [(interpretationFunctor q).Faithful]

/-- An interpretation multiplies the pieces of the state model by scalars. -/
theorem exists_pieceScalars : ∃ a l : K, a ≠ 0 ∧
    ∀ p, conjMap (strandComparison Φ) (pieceMor (singleRelations q) p) =
      pieceScalar a l p • (interpretationFunctor q).map (pieceMor (singleRelations q) p) := by
  let G := interpretationFunctor q
  let e := strandComparison Φ
  obtain ⟨h₂, u₂⟩ := isReturn_two
  obtain ⟨h₃, u₃⟩ := isReturn_three
  let cup' : (⟨[]⟩ : Spider q) ⟶ ⟨strands 2⟩ := pieceMor (singleRelations q) (.cup ())
  let vertex' : (⟨[]⟩ : Spider q) ⟶ ⟨strands 3⟩ := pieceMor (singleRelations q) (.vertex ())
  have hc : invariantPaths q 2 (G.map cup') ⟨_, h₂⟩ ≠ 0 := fun h0 => by
    refine (leadingData_model q).cup_ne ((invariantPaths_piece q (.cup ()) rfl (k := 2) rfl
      ⟨_, h₂⟩).symm.trans (Eq.trans ?_ h0))
    exact congrArg (fun f : (⟨[]⟩ : Spider q) ⟶ ⟨strands 2⟩ =>
      invariantPaths q 2 (G.map f) ⟨_, h₂⟩) ((Category.id_comp _).trans (Category.comp_id cup'))
  have hv : invariantPaths q 3 (G.map vertex') ⟨_, h₃⟩ ≠ 0 := fun h0 => by
    refine (leadingData_model q).vertex_ne [0, 3, 6] (by simp)
      ((invariantPaths_piece q (.vertex ()) rfl (k := 3) rfl ⟨_, h₃⟩).symm.trans (Eq.trans ?_ h0))
    exact congrArg (fun f : (⟨[]⟩ : Spider q) ⟶ ⟨strands 3⟩ =>
      invariantPaths q 3 (G.map f) ⟨_, h₃⟩) ((Category.id_comp _).trans (Category.comp_id vertex'))
  obtain ⟨a, ha⟩ := exists_eq_smul q h₂ u₂ (G.map cup') (conjMap e cup') hc
  obtain ⟨l, hl⟩ := exists_eq_smul q h₃ u₃ (G.map vertex') (conjMap e vertex') hv
  let S₁ : Spider q := ofColour (singleRelations q) ()
  let cup₁ : 𝟙_ (Spider q) ⟶ S₁ ⊗ S₁ := pieceMor (singleRelations q) (.cup ())
  let cap₁ : S₁ ⊗ S₁ ⟶ 𝟙_ (Spider q) := pieceMor (singleRelations q) (.cap ())
  obtain ⟨d, hd⟩ : ∃ d : S₁ ⊗ S₁ ⟶ 𝟙_ (Spider q), G.map d = conjMap e cap₁ :=
    G.map_surjective _
  let bend : (S₁ ⊗ S₁ ⟶ 𝟙_ (Spider q)) → (S₁ ⟶ 𝟙_ (Spider q) ⊗ S₁) := fun f =>
    (ρ_ S₁).inv ≫ S₁ ◁ cup₁ ≫ (α_ S₁ S₁ S₁).inv ≫ f ▷ S₁
  let _ : ExactPairing S₁ S₁ := strandPairing (singleRelations q) ()
  have hbend : Function.Injective bend := (tensorRightHomEquiv S₁ S₁ S₁ (𝟙_ (Spider q))).injective
  have hfix : bend cap₁ = (λ_ S₁).inv := by
    have h : S₁ ◁ cup₁ ≫ (α_ S₁ S₁ S₁).inv ≫ cap₁ ▷ S₁ = (ρ_ S₁).hom ≫ (λ_ S₁).inv :=
      ExactPairing.coevaluation_evaluation S₁ S₁
    simp only [bend]
    rw [h, Iso.inv_hom_id_assoc]
  have ha' : conjMap e cup₁ = a • G.map cup₁ := ha
  have hiso : ∀ {X Y : Spider q} (i : X ≅ Y) (h : X = Y), i.hom = eqToHom h →
      conjMap e i.hom = G.map i.hom ∧ conjMap e i.inv = G.map i.inv := fun {X Y} i h hi => by
    subst h
    obtain rfl : i = Iso.refl X := Iso.ext (by simpa using hi)
    simp [conjMap_id, G]
  have hρ := hiso (ρ_ S₁) rfl rfl
  have hα := hiso (α_ S₁ S₁ S₁) rfl rfl
  have hlam := hiso (λ_ S₁) rfl rfl
  have hz : G.map (bend (a • d)) = G.map (bend cap₁) := by
    have h : conjMap e (bend cap₁) = G.map (bend cap₁) := by rw [hfix]; exact hlam.2
    refine Eq.trans ?_ h
    simp only [bend, conjMap_comp, hρ.2, hα.2, conjMap_whiskerLeft, conjMap_whiskerRight, ha',
      ← hd, Functor.map_comp, MonoidalLinear.smul_whiskerRight, Functor.map_smul,
      Linear.comp_smul, Linear.smul_comp, MonoidalLinear.whiskerLeft_smul,
      Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight, G]
  have hcap : a • d = cap₁ := hbend (G.map_injective hz)
  have ha0 : a ≠ 0 := fun h0 => hc (by
    have hcap0 : cap₁ = 0 := by rw [← hcap, h0, zero_smul]
    have hS : (λ_ S₁).inv = 0 := by
      rw [← hfix, hcap0]
      simp [bend]
    have hid : 𝟙 S₁ = 0 := by
      rw [← Iso.inv_hom_id (λ_ S₁), hS, Limits.zero_comp]
    have hcup0 : cup₁ = 0 := by
      rw [← Category.comp_id cup₁, ← id_whiskerRight, hid, MonoidalPreadditive.zero_whiskerRight,
        Limits.comp_zero]
    have : G.map cup' = 0 := by
      rw [show cup' = ((0 : K) • cup' : (⟨[]⟩ : Spider q) ⟶ ⟨strands 2⟩) from
        (show cup' = 0 from hcup0).trans (zero_smul K cup').symm, G.map_smul, zero_smul]
    exact (congrArg (fun f => invariantPaths q 2 f ⟨_, h₂⟩) this).trans
      (congrFun (map_zero (invariantPaths q 2)) _))
  refine ⟨a, l, ha0, fun p => ?_⟩
  rcases p with c | c | c <;> cases c
  · exact ha
  · change conjMap e cap₁ = a⁻¹ • G.map cap₁
    rw [← hd, ← hcap, G.map_smul, smul_smul, inv_mul_cancel₀ ha0, one_smul]
  · exact hl

omit [(interpretationFunctor q).Full] [(interpretationFunctor q).Faithful] in
include hq in
/-- The value of the bigon is not zero. -/
theorem bigonScalar_ne_zero :
    power q 6 + power q 4 + power q 2 + power q (-2) + power q (-4) + power q (-6) ≠ 0 := by
  intro h
  have hu := Units.ne_zero q
  have h' : ((q : K) ^ 4 + (q : K) ^ 2 + 1) * ((q : K) ^ 8 + 1) = 0 := by
    simp only [power, Units.val_zpow_eq_zpow_val] at h
    simp only [zpow_neg, zpow_ofNat] at h
    field_simp at h
    linear_combination h
  rcases mul_eq_zero.1 h' with h1 | h1
  · refine hq.out 6 (by norm_num) (Units.ext ?_)
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    linear_combination ((q : K) ^ 2 - 1) * h1
  · refine hq.out 16 (by norm_num) (Units.ext ?_)
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    linear_combination ((q : K) ^ 8 - 1) * h1

/-- Every interpretation agrees with the state model on webs up to isomorphisms of the values. -/
theorem exists_gauge :
    ∃ γ : ∀ X, Φ.functor.obj X ≅ (interpretationFunctor q).obj X,
      ∀ (X Y : Spider q) (c : singleSignature.WebClass X.word Y.word),
        Φ.functor.map (PlanarWebCategory.ofWebClass c) ≫ (γ Y).hom =
          (γ X).hom ≫ (interpretationFunctor q).map (PlanarWebCategory.ofWebClass c) := by
  obtain ⟨a, l, ha, hp⟩ := exists_pieceScalars Φ
  let G := interpretationFunctor q
  let e := strandComparison Φ
  have hweb := fun {X Y : Spider q} (d : List singleSignature.Layer)
      (hd : singleSignature.IsWeb X.word Y.word d) => conjMap_web e (pieceScalar a l) hp d hd
  have hl : l ^ 2 = a ^ 3 := by
    set σ := power q 6 + power q 4 + power q 2 + power q (-2) + power q (-4) + power q (-6) with hσ
    let b : (⟨strands 1⟩ : Spider q) ⟶ ⟨strands 1⟩ :=
      homMk (layerProd K bigonLayers) (prod_mem_cells bigonLayers_isWeb)
    have hb : b = (-σ) • 𝟙 _ := by
      refine Hom₂.mk_eq_mk_iff.2 ?_
      rw [sub_eq_add_neg, ← neg_smul, neg_neg]
      exact mem_ideal_of_mem (Or.inr (Relation.bigon (v := q)))
        (add_mem (prod_mem_cells bigonLayers_isWeb) (Submodule.smul_mem _ _ (one_mem_cells () _)))
    have h1 : conjMap e b = pieceProd (pieceScalar a l) bigonLayers • G.map b :=
      hweb (X := ⟨strands 1⟩) (Y := ⟨strands 1⟩) bigonLayers bigonLayers_isWeb
    have h2 : conjMap e b = G.map b := by
      rw [hb, conjMap, Φ.functor.map_smul, G.map_smul, Φ.functor.map_id, G.map_id]
      simp
      rfl
    rw [h2, hb] at h1
    simp only [G.map_smul, G.map_id, smul_smul] at h1
    have h3 : (-σ - pieceProd (pieceScalar a l) bigonLayers * -σ) •
        𝟙 (G.obj (⟨strands 1⟩ : Spider q)) = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact h1
    have hne : 𝟙 (G.obj (⟨strands 1⟩ : Spider q)) ≠ 0 := fun h0 => by
      have h5 : ((Pi.single 0 1 : Fin 7 → K) ⊗ₜ[K] (1 : K)) = 0 :=
        congrArg (fun m => m.1 ((Pi.single 0 1 : Fin 7 → K) ⊗ₜ[K] (1 : K))) h0
      have h6 := congrArg (TensorProduct.rid K (Fin 7 → K)) h5
      simp at h6
    have h4 : pieceProd (pieceScalar a l) bigonLayers = 1 := by
      have := (smul_eq_zero.1 h3).resolve_right hne
      have hz : σ * (pieceProd (pieceScalar a l) bigonLayers - 1) = 0 := by linear_combination this
      exact sub_eq_zero.1 ((mul_eq_zero.1 hz).resolve_left (bigonScalar_ne_zero (q := q)))
    simp [pieceProd, pieceScalar, bigonLayers] at h4
    field_simp at h4
    linear_combination h4
  have hl0 : l ≠ 0 := fun h => ha (by simpa [h] using hl.symm)
  set t : K := a / l with ht
  have ht0 : t ≠ 0 := div_ne_zero ha hl0
  have htel : ∀ p : singleSignature.Piece,
      pieceScalar a l p * t ^ p.cod.length = t ^ p.dom.length := by
    intro p
    rcases p with c | c | c
    · simp only [pieceScalar, Piece.cod, Piece.dom, List.length_cons, List.length_nil, ht,
        Nat.zero_add, Nat.reduceAdd, pow_zero, div_pow]
      field_simp
      linear_combination -hl
    · simp only [pieceScalar, Piece.cod, Piece.dom, List.length_cons, List.length_nil, ht,
        Nat.zero_add, Nat.reduceAdd, pow_zero, div_pow]
      field_simp
      linear_combination hl
    · simp only [pieceScalar, Piece.cod, Piece.dom, List.length_cons, List.length_nil, ht,
        Nat.zero_add, Nat.reduceAdd, pow_zero, div_pow]
      field_simp
      linear_combination -hl
  refine ⟨fun X => gauge e X ≪≫
    { hom := t ^ X.word.length • 𝟙 _
      inv := (t ^ X.word.length)⁻¹ • 𝟙 _
      hom_inv_id := by
        rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ ht0),
          one_smul, Category.id_comp]
      inv_hom_id := by
        rw [Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ ht0),
          one_smul, Category.id_comp] }, fun X Y c => ?_⟩
  induction c using Quot.ind with
  | mk d =>
    have h := hweb (X := X) (Y := Y) d.1 d.2
    have htd := pieceProd_telescope (pieceScalar a l) t htel d.1 d.2
    rw [conjMap, Iso.inv_comp_eq] at h
    simp only [Iso.trans_hom, Linear.comp_smul, Category.comp_id, Linear.smul_comp]
    erw [h]
    rw [Linear.comp_smul, smul_smul, mul_comm, htd]
    rfl

end

end Skein.G2
