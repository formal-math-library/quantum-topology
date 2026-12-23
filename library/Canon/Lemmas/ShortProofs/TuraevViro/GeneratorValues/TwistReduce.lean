/-
The twist between the fixed string nets of the annulus with subdivided arcs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorCentre
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainPush
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainSquare
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainTransfer
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TwistPair
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TwistPaths

/-!
# The twist on the annulus with subdivided arcs

A decomposition of an annulus by two circles, a straight and a wound arc, all subdivided, gives a
decomposition into one cell by erasing either arc.  On fixed string nets the two differ, along the
isomorphism that sends the straight arc to the wound one, by the inverse twist of the colour of
the disc.

## Main results

* `eq_smul_relabelNet_of_chains`: the statement.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TreeShape
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open TuraevViro.Excision (CellRelabel)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- Two first sides of a cell with one side are equal. -/
theorem eq_of_walk_singleton {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
    {z a b : D} (hz : walk M z = [z]) (ha : M.face a = M.face z) (hb : M.face b = M.face z) :
    a = b := by
  have h₁ := (mem_walk_iff M z a).2 ha
  have h₂ := (mem_walk_iff M z b).2 hb
  rw [hz, List.mem_singleton] at h₁ h₂
  rw [h₁, h₂]

variable {D V E F Dc Vc Ec Fc Dp₀ Vp₀ Ep₀ Fp₀ Dp₁ Vp₁ Ep₁ Fp₁ D₀ V₀ E₀ F₀ D₁ V₁ E₁ F₁ : Type t}
  [Finite D] [Finite Dc] [Finite Dp₀] [Finite Dp₁] [Finite D₀] [Finite D₁]
  {M : CombinatorialMapB D V E F} {Mc : CombinatorialMapB Dc Vc Ec Fc}
  {P₀ : CombinatorialMapB Dp₀ Vp₀ Ep₀ Fp₀} {P₁ : CombinatorialMapB Dp₁ Vp₁ Ep₁ Fp₁}
  {M₀ : CombinatorialMapB D₀ V₀ E₀ F₀} {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
  {o : Orientation M} {oc : Orientation Mc} {p₀ : Orientation P₀} {p₁ : Orientation P₁}
  {o₀ : Orientation M₀} {o₁ : Orientation M₁}
  {base : F → D} {cc : Fc → Dc} {c₀f bB₀ : Fp₀ → Dp₀} {c₁f bB₁ : Fp₁ → Dp₁}
  {base₀ : F₀ → D₀} {base₁ base₁' : F₁ → D₁}
  {Z : F → Option (Center C)} {Zc : Fc → Option (Center C)} {W₀ : Fp₀ → Option (Center C)}
  {W₁ : Fp₁ → Option (Center C)} {Z₀ : F₀ → Option (Center C)} {Z₁ : F₁ → Option (Center C)}
  {κc : Dc → D} {κ₀ : Dp₀ → D} {κ₁ : Dp₁ → D} {lc lq ll : List D}
  {Tc : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C Mc oc cc Zc}
  {T₀ : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C P₀ p₀ c₀f W₀}
  {T₁ : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C P₁ p₁ c₁f W₁}
  {ι₀ : D₀ → Dp₀} {ι₁ : D₁ → Dp₁} {d₀ : Dp₀} {d₁ : Dp₁} {c₁ l q c₁' c₀ l' q' c₀' : D}

/-- **The fixed nets of the two erasures of the subdivided arcs differ by the inverse twist.** -/
theorem eq_smul_relabelNet_of_chains
    (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
    (hθ : IsRibbon (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality))
    (hbase : ∀ f, M.face (base f) = f) (hp : IsTwistPaths M c₁ l q c₁' c₀ l' q' c₀')
    (B₀ : VertexChain k M o base Z P₀ p₀ c₀f W₀ κ₀ lq T₀)
    (B₁ : VertexChain k M o base Z P₁ p₁ c₁f W₁ κ₁ ll T₁)
    (Bc : VertexChain k M o base Z Mc oc cc Zc κc lc Tc)
    (hS : ∀ x, x ∈ [c₁, l, q, c₁', c₀, l', q', c₀'] ↔
      x ∈ Set.range κ₀ ∧ x ∈ Set.range κ₁ ∧ x ∈ Set.range κc)
    (hll : ∀ v ∈ ll, v ∈ Set.range κ₀ ∧ M.flip v ∈ Set.range κ₀ ∧
      M.flip (M.rot v) ∈ Set.range κ₀)
    (hlc : ∀ v ∈ lc, ∀ w ∈ [v, M.flip v, M.flip (M.rot v)],
      w ∈ Set.range κ₀ ∧ w ∈ Set.range κ₁)
    (hB₀ : ∀ f, P₀.face (c₀f f) = P₀.face (bB₀ f))
    (hBY₀ : ∀ f, W₀ f ≠ none → c₀f f = bB₀ f)
    (hc₀ : EraseCompatible P₀ M₀ ι₀ d₀ p₀ o₀ bB₀ base₀)
    (hn₀ : Z₀ (hc₀.1.faceMap (P₀.face d₀)) = none) (hZ₀ : ∀ f, Z₀ (hc₀.1.faceMap f) = W₀ f)
    (hd₀ : κ₀ d₀ = q') (hd₀' : κ₀ (P₀.flip d₀) = q)
    (hk₀ : ∀ f, κ₀ (bB₀ f) ∈ [c₁, l, q, c₁', c₀, l', q', c₀'])
    (hB₁ : ∀ f, P₁.face (c₁f f) = P₁.face (bB₁ f))
    (hBY₁ : ∀ f, W₁ f ≠ none → c₁f f = bB₁ f)
    (hc₁ : EraseCompatible P₁ M₁ ι₁ d₁ p₁ o₁ bB₁ base₁)
    (hn₁ : Z₁ (hc₁.1.faceMap (P₁.face d₁)) = none) (hZ₁ : ∀ f, Z₁ (hc₁.1.faceMap f) = W₁ f)
    (hd₁ : κ₁ d₁ = l) (hd₁' : κ₁ (P₁.flip d₁) = l')
    (hk₁ : ∀ f, κ₁ (bB₁ f) ∈ [c₁, l, q, c₁', c₀, l', q', c₀'])
    (hb₁ : ∀ f, M₁.face (base₁ f) = M₁.face (base₁' f))
    (hbY₁ : ∀ f, Z₁ f ≠ none → base₁ f = base₁' f)
    (hk₁' : ∀ f, κ₁ (ι₁ (base₁' f)) ∈ [c₁, l, q, c₁', c₀, l', q', c₀'])
    (hQ : κ₁ (ι₁ (base₁' (hc₁.1.faceMap (P₁.face d₁)))) = q)
    (R : CellRelabel M₀ M₁) (hZ : ∀ f, Z₀ f = Z₁ (R.face f))
    (ho : ∀ d, o₀.1 d = o₁.1 (R.dart d)) (hb : ∀ f, R.dart (base₀ f) = base₁' (R.face f))
    (hR : ∀ zs : List D₀, zs.map (fun z => κ₀ (ι₀ z)) = ll ++ lc →
      zs.map (fun z => κ₁ (ι₁ (R.dart z))) = lq ++ lc)
    (hRl : ∀ z, κ₀ (ι₀ z) = l → κ₁ (ι₁ (R.dart z)) = q) {t : k}
    (ht : (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).inv.app
        (treeColour (Z (M.face c₀')) ⊗ 𝟙_ (DrinfeldCenter C)) = t • 𝟙 _)
    (z : fixedNets k M o base Z) (y₀ : extendedSpace k C M₀ o₀ base₀ Z₀)
    (y₁ : extendedSpace k C M₁ o₁ base₁' Z₁)
    (hy₀ : y₀ = extendedEraseEdgeNet k hc₀ hn₀
      (extendedPrecomp (fun f => eqToHom (congrArg discSource (hZ₀ f)))
        (extendedRebase k p₀ hB₀ hBY₀ (T₀ z.1))))
    (hy₁ : y₁ = extendedRebase k o₁ hb₁ hbY₁ (extendedEraseEdgeNet k hc₁ hn₁
      (extendedPrecomp (fun f => eqToHom (congrArg discSource (hZ₁ f)))
        (extendedRebase k p₁ hB₁ hBY₁ (T₁ z.1)))))
    (hf : relabelNet R hZ ho hb k y₀ ∈ fixedNets k M₁ o₁ base₁' Z₁)
    (hf₁ : y₁ ∈ fixedNets k M₁ o₁ base₁' Z₁) :
    y₁ = t • relabelNet R hZ ho hb k y₀ := by
  -- the two chains in the two orders, and the circles
  obtain ⟨Da, Va, Ea, Fa, _, N₀₁, pa, ca, Wa, κa₀, κa₁, la₀, la₁, A₀', A₁', hA₀', hA₁', hcomm,
    hla₀, hla₁, heq⟩ := B₀.exists_chainSquare B₁ hll
  have hrange : ∀ x, x ∈ Set.range (κ₀ ∘ κa₀) ↔ x ∈ Set.range κ₀ ∧ x ∈ Set.range κ₁ := fun x => by
    rw [(B₀.trans hA₀').mem_range_iff k x, hla₀, B₀.mem_range_iff k, B₁.mem_range_iff k,
      List.forall_mem_append]
  obtain ⟨Dn, Vn, En, Fn, _, N, pn, cn, Wn, κn, -, lcn, -, Cn, -, hCn, -, -, hlcn, -, -⟩ :=
    (B₀.trans hA₀').exists_chainSquare Bc fun v hv =>
      ⟨(hrange _).2 (hlc v hv _ (by simp)), (hrange _).2 (hlc v hv _ (by simp)),
        (hrange _).2 (hlc v hv _ (by simp))⟩
  have hW := (B₀.trans hA₀').trans hCn
  have hι : ∀ x, x ∈ Set.range (κ₀ ∘ κa₀ ∘ κn) ↔ x ∈ [c₁, l, q, c₁', c₀, l', q', c₀'] := fun x => by
    rw [hS, show κ₀ ∘ κa₀ ∘ κn = (κ₀ ∘ κa₀) ∘ κn from rfl, hW.mem_range_iff k x, hlcn, hla₀,
      B₀.mem_range_iff k, B₁.mem_range_iff k, Bc.mem_range_iff k]
    simp only [List.forall_mem_append, and_assoc]
  have hA₀ := hA₀'.trans hCn
  have hA₁ := hA₁'.trans hCn
  have hsq : ∀ y, κ₁ (κa₁ (κn y)) = κ₀ (κa₀ (κn y)) := fun y => (hcomm _).symm
  have hkept₀ : ∀ x, κ₀ x ∈ [c₁, l, q, c₁', c₀, l', q', c₀'] → x ∈ Set.range (κa₀ ∘ κn) :=
    fun x hx => by
      obtain ⟨y, hy⟩ := (hι _).2 hx
      exact ⟨y, B₀.injective k hy⟩
  have hkept₁ : ∀ x, κ₁ x ∈ [c₁, l, q, c₁', c₀, l', q', c₀'] → x ∈ Set.range (κa₁ ∘ κn) :=
    fun x hx => by
      obtain ⟨y, hy⟩ := (hι _).2 hx
      exact ⟨y, B₁.injective k ((hsq y).trans hy)⟩
  -- the minimal decomposition
  obtain ⟨L, x, Q, y, ⟨iL, iL', iQ, iQ'⟩, ⟨ix, ix', iy, iy'⟩, hwL, hwl, hwx, hwy, hcov, hV⟩ :=
    hp.walks_of_chain hW hι
  have hcf : ∀ f, N.face (cn f) = f := hW.face_base' k hbase
  -- the two contractions below
  obtain ⟨e₀, he₀, heY₀, Dm₀, Vm₀, Em₀, Fm₀, _, N₀, pm₀, cm₀, Wm₀, μ₀, j₀, dn₀, lm₀, S₀, hcn₀,
    hnn₀, hWn₀, hS₀, hsq₀, hdn₀, hlm₀, heq₀⟩ := hA₀.exists_push hB₀ hBY₀ hc₀ hn₀ hZ₀
      (fun f => hkept₀ _ (hk₀ f)) (hkept₀ _ (by rw [hd₀]; simp)) (hkept₀ _ (by rw [hd₀']; simp))
  obtain rfl : dn₀ = N.flip Q := hW.injective k (by
    show κ₀ ((κa₀ ∘ κn) dn₀) = κ₀ (κa₀ (κn (N.flip Q)))
    rw [hdn₀, hd₀]
    exact iQ'.symm)
  obtain ⟨e₁, he₁, heY₁, Dm₁, Vm₁, Em₁, Fm₁, _, N₁, pm₁, cm₁, Wm₁, μ₁, j₁, dn₁, lm₁, S₁, hcn₁,
    hnn₁, hWn₁, hS₁, hsq₁, hdn₁, hlm₁, heq₁⟩ := hA₁.exists_push hB₁ hBY₁ hc₁ hn₁ hZ₁
      (fun f => hkept₁ _ (hk₁ f)) (hkept₁ _ (by rw [hd₁]; simp)) (hkept₁ _ (by rw [hd₁']; simp))
  obtain rfl : L = dn₁ := hW.injective k (by
    show κ₀ (κa₀ (κn L)) = κ₀ (κa₀ (κn dn₁))
    rw [← hsq dn₁, show κ₁ (κa₁ (κn dn₁)) = l from (congrArg κ₁ hdn₁).trans hd₁]
    exact iL)
  have hb₁'f : ∀ f, M₁.face (base₁' f) = f := fun f => (hb₁ f).symm.trans (hc₁.2.2.2.2.1 f)
  obtain ⟨cm₁', S₁', hm₁, hmY₁, hS₁', heqr⟩ := hS₁.exists_rebase hb₁'f hb₁ hbY₁ fun f =>
    mem_range_of_push hc₁.1 hA₁ (hkept₁ _ (by rw [hd₁]; simp)) (hkept₁ _ (by rw [hd₁']; simp))
      hS₁ hlm₁ (hkept₁ _ (hk₁' f))
  -- the isomorphism below
  have hlist : lm₀.map R.dart = lm₁ := by
    refine List.map_injective_iff.2 (fun a b e => hc₁.1.injective (B₁.injective k e))
      (a₁ := lm₀.map R.dart) (a₂ := lm₁) ?_
    have h₁ : lm₀.map (fun z => κ₀ (ι₀ z)) = ll ++ lc := by
      rw [show (fun z => κ₀ (ι₀ z)) = κ₀ ∘ ι₀ from rfl, ← List.map_map, hlm₀, List.map_append,
        List.map_map, hla₀, hlcn]
    rw [List.map_map]
    refine (hR lm₀ h₁).trans (Eq.symm ?_)
    rw [show (fun a => κ₁ (ι₁ a)) = κ₁ ∘ ι₁ from rfl, ← List.map_map, hlm₁, List.map_append,
      List.map_map, hla₁, ← hlcn]
    exact congrArg _ (List.map_congr_left fun a _ => (hcomm a).symm)
  obtain ⟨R', hZ', ho', hb', hRd, hSR⟩ := hS₀.exists_relabel hS₁' R hZ ho hb hlist
  have hR' : ∀ a, j₀ a = L → j₁ (R'.dart a) = Q := fun a ha => hW.injective k (by
    show κ₀ (κa₀ (κn (j₁ (R'.dart a)))) = κ₀ (κa₀ (κn Q))
    rw [← hsq, show κ₁ (κa₁ (κn (j₁ (R'.dart a)))) = κ₁ (ι₁ (μ₁ (R'.dart a))) from
      (congrArg κ₁ (hsq₁ _)).symm, ← hRd, hRl _ ((congrArg κ₀ (hsq₀ a)).trans
        ((congrArg (fun w => κ₀ (κa₀ (κn w))) ha).trans iL))]
    exact iQ.symm)
  -- the first side of the new cell on the side of the wound arc
  have hQ' : j₁ (cm₁' (hcn₁.1.faceMap (N.face L))) = Q := by
    set g := hcn₁.1.faceMap (N.face L) with hg
    have hL' : κa₁ (κn L) = d₁ := B₁.injective k ((hsq L).trans (iL.trans hd₁.symm))
    have hl' : κa₁ (κn (N.flip L)) = P₁.flip d₁ :=
      B₁.injective k ((hsq _).trans (iL'.trans hd₁'.symm))
    have hnew : M₁.face (μ₁ (cm₁' g)) = hc₁.1.faceMap (P₁.face d₁) := by
      have hgf : hcn₁.1.faceMap (N.face (j₁ (cm₁' g))) = hcn₁.1.faceMap (N.face L) := by
        rw [hcn₁.1.faceMap_face, hS₁'.face_base' k hb₁'f]
      rw [← hc₁.1.faceMap_face, hsq₁]
      rcases (hcn₁.1.faceMap_eq_iff _ _).1 hgf with e | ⟨e | e, -⟩
      · exact congrArg hc₁.1.faceMap
          (((hA₁.face_eq_iff k _ _).1 e).trans (congrArg P₁.face hL'))
      · exact congrArg hc₁.1.faceMap
          (((hA₁.face_eq_iff k _ _).1 e).trans (congrArg P₁.face hL'))
      · exact (congrArg hc₁.1.faceMap (((hA₁.face_eq_iff k _ _).1 e).trans
          (congrArg P₁.face hl'))).trans hc₁.faceMap_face_flip
    refine hW.injective k ?_
    show κ₀ (κa₀ (κn (j₁ (cm₁' g)))) = κ₀ (κa₀ (κn Q))
    rw [← hsq, show κ₁ (κa₁ (κn (j₁ (cm₁' g)))) = κ₁ (ι₁ (μ₁ (cm₁' g))) from
      (congrArg κ₁ (hsq₁ _)).symm, ← hS₁'.base_eq k hb₁'f, hnew, hQ]
    exact iQ.symm
  -- the colour of the disc
  have hcolour : Wn (N.face (N.flip x)) = Z (M.face c₀') := by
    rw [← hW.colour_eq k hbase (N.face (N.flip x)),
      (hW.face_eq_iff k _ _).1 (hcf (N.face (N.flip x)))]
    exact congrArg (fun w => Z (M.face w)) ix'
  have hoff : ∀ f, f ≠ N.face L → f ≠ N.face (N.flip L) → e₁ f = e₀ f := fun f h₁ h₂ => by
    rcases hcov f with e | e | e | e
    · exact absurd e h₁
    · exact absurd e h₂
    · exact eq_of_walk_singleton hwx ((hcn₁.face_base f).trans e) ((hcn₀.face_base f).trans e)
    · exact eq_of_walk_singleton hwy ((hcn₁.face_base f).trans e) ((hcn₀.face_base f).trans e)
  -- the base case
  let w := Cn (A₀' (T₀ z.1))
  have hw : w ∈ fixedNets k N pn cn Wn := (hW.injOn_fixedNets k hdim).1 z.2
  have hw₁ : extendedRebase k pn he₁ heY₁ w ∈ fixedNets k N pn e₁ Wn :=
    extendedRebase_mem_fixedNets k he₁ heY₁ hw
  have hy₀' : S₀ y₀ = extendedEraseEdgeNet k hcn₀ hnn₀
      (extendedPrecomp (fun f => eqToHom (congrArg discSource (hWn₀ f)))
        (extendedRebase k pn (fun f => (he₁ f).symm.trans (he₀ f))
          (fun f hf => (heY₁ f hf).symm.trans (heY₀ f hf))
          (extendedRebase k pn he₁ heY₁ w))) := by
    rw [extendedRebase_trans, hy₀]
    exact heq₀ _
  have hy₁' : S₁' y₁ = extendedRebase k pm₁ hm₁ hmY₁ (extendedEraseEdgeNet k hcn₁ hnn₁
      (extendedPrecomp (fun f => eqToHom (congrArg discSource (hWn₁ f)))
        (extendedRebase k pn he₁ heY₁ w))) := by
    rw [hy₁, ← heqr]
    refine congrArg _ ((heq₁ _).trans ?_)
    show _ = _
    rw [show w = Cn (A₁' (T₁ z.1)) from congrArg Cn (heq z.1)]
    rfl
  have hfix : relabelNet R' hZ' ho' hb' k (S₀ y₀) ∈ fixedNets k N₁ pm₁ cm₁' Wm₁ := by
    rw [hSR]
    exact (hS₁'.injOn_fixedNets k hdim).1 hf
  have key := eq_smul_relabelNet_of_twist hdim hθ hwL hwl hwx hwy hcov hV hcn₀ hnn₀ hWn₀
    (fun f => (he₁ f).symm.trans (he₀ f)) (fun f hf => (heY₁ f hf).symm.trans (heY₀ f hf)) hoff
    hcn₁ hnn₁ hWn₁ hm₁ hmY₁ hQ' R' hZ' ho' hb' hR'
    (t := t) (by
      have : ∀ A, A = Z (M.face c₀') →
          (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).inv.app
            (treeColour A ⊗ 𝟙_ (DrinfeldCenter C)) = t • 𝟙 _ := fun A hA => by subst hA; exact ht
      exact this _ hcolour)
    ⟨_, hw₁⟩ (S₀ y₀) (S₁' y₁) hy₀' hy₁' hfix ((hS₁'.injOn_fixedNets k hdim).1 hf₁)
  refine (hS₁'.injOn_fixedNets k hdim).2 hf₁
    (Submodule.smul_mem (fixedNets k M₁ o₁ base₁' Z₁) t hf) ?_
  rw [map_smul, ← hSR]
  exact key

end ShortProofs.TuraevViroExtended
