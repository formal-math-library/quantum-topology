import Canon.LanglandsSatake.PullbackComparison
import Canon.Lemmas.LanglandsSatake.Fibre.PairingLinear
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.CodimensionPairing
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ClassDegrees
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.GysinDegrees
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapSigns

/-!
# Moved Gysin classes at the generic fibre

In the setting of a generic fibre, `π γ = ι h`, let `Γι` and `Γ` be Gysin families of the two
closed immersions: on the part of dimension `m` they have degree `-m`.  Moving a Gysin class of
`ι` by a family of classes by codimension `φ`, which is one family `b` followed, up to signs, by
inverse images of endomorphisms, gives the Gysin class of `γ` of the inverse image along `h` of
the classes followed by one endomorphism for each parity of the degree.

## Main results

* `LanglandsSatake.exists_sum_gysin_eq`, `LanglandsSatake.exists_gysin_step_eq`
-/

noncomputable section

universe w v v' v'' v₀ u u₁ u₁' u₁'' u₀

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison CategoryTheory.Abelian

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

section Abstract

variable {C : Type u₁} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {C' : Type u₁'} [Category.{v'} C'] [Abelian C'] [HasExt.{w} C']
  {D : Type u₁''} [Category.{v''} D] [Abelian D] [HasExt.{w} D]
  {D₀ : Type u₀} [Category.{v₀} D₀] [Abelian D₀] [HasExt.{w} D₀]

/-- A class of degree `i` after the images of a family is the image of another family after a
class of that degree when it is so in every degree. -/
theorem gradedComp_gradedSingle_eq_of_forall (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (G : D₀ ⥤ D) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] {A B : C} {A₁ B₁ : D₀} {i : ℕ} (φ : Ext (F.obj B) (G.obj B₁) i)
    (b : Ext (F.obj A) (G.obj A₁) i) (z : ∀ m, Ext A B m) (z' : ∀ m, Ext A₁ B₁ m)
    (h : ∀ (m l : ℕ) (hl : m + i = l), ((z m).mapExactFunctor F).comp φ hl =
      b.comp ((z' m).mapExactFunctor G) (show i + m = l by omega)) :
    gradedComp (LanglandsSatake.gradedMap F z) (gradedSingle φ) =
      gradedComp (gradedSingle b) (LanglandsSatake.gradedMap G z') := by
  funext l
  rcases Nat.lt_or_ge l i with hl | hl
  · rw [gradedComp_gradedSingle_eq_zero _ _ hl, gradedSingle_gradedComp_eq_zero _ _ hl]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [gradedSingle_gradedComp]
  refine Eq.trans ?_ (h m (i + m) (add_comm m i))
  suffices ∀ (l : ℕ) (hl : m + i = l), gradedComp (LanglandsSatake.gradedMap F z) (gradedSingle
      φ) l =
      ((z m).mapExactFunctor F).comp φ hl from this _ (add_comm m i)
  rintro _ rfl
  exact gradedComp_gradedSingle _ _ _

/-- A family vanishing outside a finite set is the sum of its components. -/
theorem eq_sum_gradedSingle {A B : C} {x : ∀ n, Ext A B n} {s : Finset ℕ}
    (hs : ∀ n ∉ s, x n = 0) : x = ∑ i ∈ s, gradedSingle (x i) :=
  funext fun n => by
    rw [Finset.sum_apply, Finset.sum_eq_single n (fun i _ hi => by
      rw [gradedSingle, dif_neg hi]) (fun hn => by rw [gradedSingle_self, hs n hn]),
      gradedSingle_self]

variable {I : C ⥤ C'} [I.Additive] [PreservesFiniteLimits I] [PreservesFiniteColimits I]
  {F : C' ⥤ D} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {G : D₀ ⥤ D} [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {H : C ⥤ D₀} [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  {O N : C} {O' : C'} {O'' : D} {v : O'' ⟶ F.obj O'} {Γι : ∀ i, Ext O' (I.obj O) i}
  {Γ : ∀ i, Ext O'' (G.obj (H.obj O)) i}

/-- When every part of a Gysin class moved by every component of a family is the Gysin class of
an inverse image along periodic endomorphisms, so is the whole moved class. -/
theorem exists_sum_gysin_eq {P : ℕ → (O ⟶ O)} (hP : ∀ m, P m ≫ P m = P m)
    (hsum : ∃ S : Finset ℕ, ∑ m ∈ S, P m = 𝟙 O)
    {φ : ∀ i, Ext (F.obj (I.obj N)) (G.obj (H.obj N)) i}
    (hφ : ∃ s : Finset ℕ, ∀ n ∉ s, φ n = 0)
    (hstep : ∀ m n, ∃ c : ℕ → (N ⟶ N), (∀ l, c (l + 2) = c l) ∧ ∀ z : ∀ i, Ext O N i,
      gradedPre v (gradedComp (LanglandsSatake.gradedMap F (gradedComp (gradedPost Γι (I.map (P m)))
          (LanglandsSatake.gradedMap I (gradedPre (P m) z)))) (gradedSingle (φ n))) =
        gradedComp Γ (LanglandsSatake.gradedMap G (LanglandsSatake.gradedMap H
          (fun l => (z l).comp (Ext.mk₀ (c l)) (add_zero l))))) :
    ∃ u : ℕ → (N ⟶ N), (∀ l, u (l + 2) = u l) ∧ ∀ z : ∀ i, Ext O N i,
      gradedPre v (gradedComp (LanglandsSatake.gradedMap F (gradedComp Γι
          (LanglandsSatake.gradedMap I z))) φ) =
        gradedComp Γ (LanglandsSatake.gradedMap G (LanglandsSatake.gradedMap H
          (fun l => (z l).comp (Ext.mk₀ (u l)) (add_zero l)))) := by
  obtain ⟨S, hS⟩ := hsum
  obtain ⟨s, hs⟩ := hφ
  choose c hc hstep using hstep
  refine ⟨fun l => ∑ i ∈ S ×ˢ s, c i.1 i.2 l,
    fun l => Finset.sum_congr rfl fun i _ => hc i.1 i.2 l, fun z => ?_⟩
  let Ψ := AddMonoidHom.mk' (fun t : ∀ i, Ext O N i => gradedComp Γ
      (LanglandsSatake.gradedMap G (LanglandsSatake.gradedMap H t)))
    fun t t' => by rw [gradedMap_add, gradedMap_add, gradedComp_add]
  let M := AddMonoidHom.mk' (fun t : ∀ i, Ext (F.obj (I.obj N)) (G.obj (H.obj N)) i =>
    gradedPre v (gradedComp (LanglandsSatake.gradedMap F (gradedComp Γι
        (LanglandsSatake.gradedMap I z))) t))
    fun t t' => by rw [gradedComp_add, gradedPre_add]
  let Θ := AddMonoidHom.mk' (fun g : O ⟶ O => gradedComp (gradedPost Γι (I.map g))
      (LanglandsSatake.gradedMap I z))
    fun g g' => by
      rw [← add_gradedComp]
      exact congrArg (gradedComp · _) (funext fun n => by
        simp [gradedPost, Functor.map_add, Ext.mk₀_add, Ext.comp_add])
  have hΘ : gradedComp Γι (LanglandsSatake.gradedMap I z) = ∑ m ∈ S,
      gradedComp (gradedPost Γι (I.map (P m))) (LanglandsSatake.gradedMap I
          (gradedPre (P m) z)) := by
    have h : gradedComp Γι (LanglandsSatake.gradedMap I z) = Θ (∑ m ∈ S, P m) := by simp [Θ, hS,
        gradedPost_id]
    rw [h, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Θ, AddMonoidHom.mk'_apply, gradedMap_gradedPre, gradedPost_gradedComp,
      gradedPre_gradedPre, ← Functor.map_comp, hP]
  have hu : (fun l => (z l).comp (Ext.mk₀ (∑ i ∈ S ×ˢ s, c i.1 i.2 l)) (add_zero l)) =
      ∑ i ∈ S ×ˢ s, fun l => (z l).comp (Ext.mk₀ (c i.1 i.2 l)) (add_zero l) := funext fun l => by
    rw [Finset.sum_apply]
    exact map_sum (AddMonoidHom.mk' (fun f : N ⟶ N => (z l).comp (Ext.mk₀ f) (add_zero l))
      fun f f' => by rw [Ext.mk₀_add, Ext.comp_add]) _ _
  change M φ = Ψ _
  rw [eq_sum_gradedSingle hs, map_sum, hu, map_sum, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun n _ => ?_
  let Φ := AddMonoidHom.mk' (fun t : ∀ i, Ext O' (I.obj N) i =>
    gradedPre v (gradedComp (LanglandsSatake.gradedMap F t) (gradedSingle (φ n))))
    fun t t' => by rw [gradedMap_add, add_gradedComp, gradedPre_add]
  change Φ (gradedComp Γι (LanglandsSatake.gradedMap I z)) = _
  rw [hΘ, map_sum]
  exact Finset.sum_congr rfl fun m _ => hstep m n z

variable [EnoughInjectives D] [EnoughInjectives D₀] {q : ℤ → ℕ → (𝟭 D ⟶ 𝟭 D)}

omit [PreservesFiniteLimits H] [PreservesFiniteColimits H] [HasExt.{w} C] [Abelian C] [H.Additive]
    in
/-- A family of the degree of a part of `Γ`, concentrated on it, is `Γ` followed by the image of a
map, the functor being full on the object. -/
theorem exists_eq_gradedPost_map_map (hq : IsDegreeParts q) {p : 𝟭 D₀ ⟶ 𝟭 D₀} {e : ℤ} {P : O ⟶ O}
    (hP : H.map P = p.app (H.obj O)) (hPP : P ≫ P = P)
    (hΓ : HasDegree q e (gradedPost Γ (G.map (H.map P))))
    (hfull : Function.Surjective fun a : O ⟶ O => H.map a)
    (hsurj : ∀ x : ∀ i, Ext O'' (G.obj (H.obj O)) i, ∃ w : ∀ i, Ext (H.obj O) (H.obj O) i,
      gradedComp Γ (LanglandsSatake.gradedMap G w) = x) {c : ∀ i, Ext O'' (G.obj (H.obj O)) i}
    (hc : HasDegree q e c) :
    ∃ a : O ⟶ O, gradedPost c (G.map (H.map P)) = gradedPost Γ (G.map (H.map a)) := by
  obtain ⟨w, hw⟩ := hsurj (gradedPost c (G.map (H.map P)))
  rw [hP] at hΓ
  obtain ⟨a, ha⟩ := exists_eq_gradedPost_map_of_hasDegree hq hΓ (hc.gradedPost (G.map (H.map P)))
    (by rw [gradedPost_gradedPost, ← hP, ← G.map_comp, ← H.map_comp, hPP]) hw
  obtain ⟨a', ha'⟩ := hfull (p.app _ ≫ a)
  exact ⟨a', ha.trans (congrArg (fun f => gradedPost Γ (G.map f)) ha'.symm)⟩

variable [EnoughInjectives C]

/-- The Gysin classes of a part, moved by one component of a family, are Gysin classes of inverse
images. -/
theorem exists_gysin_step_eq (hq : IsDegreeParts q) {p : 𝟭 D₀ ⟶ 𝟭 D₀} {e : ℤ} {P : O ⟶ O}
    (hP : H.map P = p.app (H.obj O)) (hPP : P ≫ P = P)
    (hΓ : HasDegree q e (gradedPost Γ (G.map (H.map P))))
    (hfull : Function.Surjective fun a : O ⟶ O => H.map a)
    (hcentral : ∀ a : O ⟶ O, ∃ θ : 𝟭 C ⟶ 𝟭 C, θ.app O = a)
    (hsurj : ∀ x : ∀ i, Ext O'' (G.obj (H.obj O)) i, ∃ w : ∀ i, Ext (H.obj O) (H.obj O) i,
      gradedComp Γ (LanglandsSatake.gradedMap G w) = x) {n : ℕ} {b : Ext (F.obj (I.obj O)) (G.obj
          (H.obj O)) n}
    (hb : HasDegree q e (gradedPre v (gradedComp (LanglandsSatake.gradedMap F
        (gradedPost Γι (I.map P)))
      (gradedSingle b)))) {φ : Ext (F.obj (I.obj N)) (G.obj (H.obj N)) n}
    (htr : ∃ g : N ⟶ N, ∀ (m : ℕ) (y : Ext O N m) (l : ℕ) (hl : m + n = l),
      ((y.mapExactFunctor I).mapExactFunctor F).comp φ hl =
        ((-1 : ℤ) ^ (n * m)) • b.comp (((y.comp (Ext.mk₀ g) (add_zero m)).mapExactFunctor
          H).mapExactFunctor G) (show n + m = l by omega)) :
    ∃ c : ℕ → (N ⟶ N), (∀ l, c (l + 2) = c l) ∧ ∀ z : ∀ i, Ext O N i,
      gradedPre v (gradedComp (LanglandsSatake.gradedMap F (gradedComp (gradedPost Γι (I.map P))
          (LanglandsSatake.gradedMap I (gradedPre P z)))) (gradedSingle φ)) =
        gradedComp Γ (LanglandsSatake.gradedMap G (LanglandsSatake.gradedMap H
          (fun l => (z l).comp (Ext.mk₀ (c l)) (add_zero l)))) := by
  obtain ⟨g, htr⟩ := htr
  obtain ⟨a, ha⟩ := exists_eq_gradedPost_map_map hq hP hPP hΓ hfull hsurj hb
  obtain ⟨θ, hθ⟩ := hcentral a
  let c : ℕ → (N ⟶ N) := fun l => ((-1 : ℤ) ^ (n * l)) • (g ≫ θ.app N)
  refine ⟨c, fun l => ?_, fun z => ?_⟩
  · simp only [c, Nat.mul_add, pow_add, pow_mul' _ n 2, neg_one_sq, one_pow, mul_one]
  let tw : (∀ i, Ext O N i) → ∀ i, Ext O N i := fun y i =>
    ((-1 : ℤ) ^ (n * i)) • (y i).comp (Ext.mk₀ g) (add_zero i)
  have e₁ : gradedComp (LanglandsSatake.gradedMap F (LanglandsSatake.gradedMap I (gradedPre P
      z))) (gradedSingle φ) =
      gradedComp (gradedSingle b) (LanglandsSatake.gradedMap G (LanglandsSatake.gradedMap H (tw
          (gradedPre P z)))) :=
    gradedComp_gradedSingle_eq_of_forall F G φ b (LanglandsSatake.gradedMap I (gradedPre P z))
      (LanglandsSatake.gradedMap H (tw (gradedPre P z))) fun i l hl =>
        (htr i (gradedPre P z i) l hl).trans
          (map_zsmul (AddMonoidHom.mk' (fun t : Ext O N i => b.comp
            ((t.mapExactFunctor H).mapExactFunctor G) (show n + i = l by omega)) fun t t' => by
                simp [Ext.mapExactFunctor_add]) _ _).symm
  have e₂ : tw (gradedPre P z) = gradedPre P (tw z) := funext fun i => by
    simp only [tw, gradedPre, Ext.comp_assoc_of_third_deg_zero]
    exact (map_zsmul (AddMonoidHom.mk' (fun t : Ext O N i => (Ext.mk₀ P).comp t (zero_add i))
      fun t t' => by simp) _ _).symm
  have e₃ : gradedPre a (tw z) =
      fun l => (z l).comp (Ext.mk₀ (c l)) (add_zero l) := funext fun i => by
    rw [← hθ]
    simp only [tw, c, gradedPre]
    rw [mk₀_app_comp]
    exact ((map_zsmul (AddMonoidHom.mk' (fun t : Ext O N i => t.comp (Ext.mk₀ (θ.app N))
      (add_zero i)) fun t t' => by simp) _ _).trans (by
        simp [Ext.comp_assoc_of_second_deg_zero])).trans
          (map_zsmul (AddMonoidHom.mk' (fun f : N ⟶ N => (z i).comp (Ext.mk₀ f) (add_zero i))
            fun f f' => by rw [Ext.mk₀_add, Ext.comp_add]) _ _).symm
  rw [gradedMap_gradedComp, gradedComp_assoc, e₁, e₂, ← gradedComp_assoc, ← gradedPre_gradedComp,
    ← e₃, gradedMap_gradedPre, gradedMap_gradedPre, gradedMap_gradedPre, gradedMap_gradedPre,
    ← gradedPost_gradedComp, ← gradedPost_gradedComp, ha]

end Abstract

variable {k : Type u} [Field k]

section Parts

variable {X Y : Over (Spec (CommRingCat.of k))}

/-- A smooth map of relative dimension `d` raises dimensions by `d`. -/
theorem preimage_dimensionLocus_le_add (h : X ⟶ Y) {d : ℕ} [SmoothOfRelativeDimension d h.left]
    (m : ℕ) : h.left ⁻¹ᵁ dimensionLocus Y m ≤ dimensionLocus X (d + m) := fun x hx => by
  refine Opens.mem_sSup.2 ⟨h.left ⁻¹ᵁ dimensionLocus Y m, ?_, hx⟩
  change SmoothOfRelativeDimension (d + m) ((h.left ⁻¹ᵁ dimensionLocus Y m).ι ≫ X.hom)
  rw [← Over.w h, ← Category.assoc, ← morphismRestrict_ι, Category.assoc]
  have := smoothOfRelativeDimension_dimensionLocus Y m
  have : SmoothOfRelativeDimension d (h.left ∣_ dimensionLocus Y m) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback
      (isPullback_morphismRestrict h.left _).flip inferInstance
  exact smoothOfRelativeDimension_comp (n := d) (m := m) _ _

/-- An endomorphism fixing one inclusion of a decomposition and killing the others is its
projection. -/
private theorem eq_of_sum_eq_id {C : Type*} [Category C] [Preadditive C] {O : C} {Z : ℕ → C}
    {i : ∀ n, Z n ⟶ O} {r : ∀ n, O ⟶ Z n} {p : ℕ → (O ⟶ O)} (hp : ∀ n, r n ≫ i n = p n)
    {S : Finset ℕ} (hS : ∑ n ∈ S, p n = 𝟙 O) {m : ℕ} (hm : m ∈ S) {P : O ⟶ O}
    (hP : ∀ n, i n ≫ P = if m = n then i n else 0) : P = p m := by
  rw [← Category.id_comp P, ← hS, Preadditive.sum_comp, Finset.sum_eq_single_of_mem m hm]
  · rw [← hp, Category.assoc, hP, if_pos rfl]
  · intro n _ hn
    rw [← hp, Category.assoc, hP, if_neg (Ne.symm hn), comp_zero]

/-- The projection of a part of the functions is that of its dimension. -/
theorem clopenProjection_app_structureModule [Smooth X.hom] [CompactSpace X.left] (m : ℕ) :
    (clopenProjection (differentialOperatorSheaf X) (isClosed_dimensionLocus' X m)).app
      (structureModule X) = dimensionProjection X m := by
  classical
  have : QuasiCompact X.hom := (quasiCompact_iff_compactSpace X.hom).2 inferInstance
  obtain ⟨s, hs⟩ := exists_dimensionLocus_le (X := X)
  exact eq_of_sum_eq_id (structureModuleRetraction_sectionsSupportedInι (X := X))
    (sum_dimensionProjection X (s := insert m s) fun n hn =>
      hs n fun h => hn (Finset.mem_insert_of_mem h)) (Finset.mem_insert_self m s)
    fun n => sectionsSupportedInι_clopenProjection X n m

/-- The projections to disjoint parts covering the space add up to the identity. -/
private theorem sum_clopenProjection_app {T : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {V : ℕ → Opens T}
    (hV : ∀ m, IsClosed (V m : Set T)) (hd : Pairwise fun i j => V i ⊓ V j = ⊥) {s : Finset ℕ}
    (hs : s.sup V = ⊤) (O : SheafOfModules.{u} R) :
    ∑ m ∈ s, (clopenProjection R (hV m)).app O = 𝟙 O := by
  have htc : IsClosed ((⊤ : Opens T) : Set T) := by
    rw [Opens.coe_top]
    exact isClosed_univ
  rw [← NatTrans.app_sum, sum_clopenProjection s hV hd (hs ▸ htc), clopenProjection_congr hs _ htc,
    clopenProjection_top]
  rfl

/-- The parts of the occurring dimensions add up to the identity. -/
theorem exists_sum_clopenProjection_dimensionLocus [Smooth X.hom] [CompactSpace X.left]
    (O : SheafOfModules.{u} (differentialOperatorSheaf X)) : ∃ s : Finset ℕ,
      ∑ m ∈ s, (clopenProjection (differentialOperatorSheaf X)
        (isClosed_dimensionLocus' X m)).app O = 𝟙 O := by
  have : QuasiCompact X.hom := (quasiCompact_iff_compactSpace X.hom).2 inferInstance
  obtain ⟨s, hs⟩ := exists_dimensionLocus_le (X := X)
  exact ⟨s, sum_clopenProjection_app (isClosed_dimensionLocus' X)
    (fun i j hij => eq_bot_iff.2 fun x ⟨hi, hj⟩ => (hij (dimensionLocus_unique hi hj)).elim)
    (eq_top_iff.2 fun x _ => by
      obtain ⟨m, hm⟩ := exists_mem_dimensionLocus (X := X) x
      refine (Finset.le_sup (f := dimensionLocus X) (b := m) ?_) hm
      by_contra h
      exact Set.notMem_empty x (Opens.coe_bot (α := X.left) ▸ hs m h ▸ hm)) O⟩

end Parts

/-- The projections to the parts of dimension `n - e`. -/
def degreePart (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] (e : ℤ) (n : ℕ) :
    𝟭 (SheafOfModules.{u} (differentialOperatorSheaf X)) ⟶
      𝟭 (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  clopenProjection (differentialOperatorSheaf X) (isClosed_degreeLocus e n)

/-- The parts are orthogonal and numbered by their dimensions. -/
theorem isDegreeParts_degreePart (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] :
    IsDegreeParts (degreePart X) := fun e e' n n' => by
  refine ⟨fun h => (clopenProjection_comp _ _).trans (clopenProjection_congr
    (inf_eq_left.2 fun x hx => ?_) _ _), fun h => (clopenProjection_comp _ _).trans
      ((clopenProjection_congr (eq_bot_iff.2 fun x hx => ?_) _
        (by rw [Opens.coe_bot]; exact isClosed_empty)).trans (clopenProjection_bot _))⟩
  · obtain ⟨m, hm⟩ := exists_mem_dimensionLocus (X := X) x
    have := (mem_degreeLocus_iff hm).1 hx
    exact (mem_degreeLocus_iff hm).2 (by omega)
  · obtain ⟨m, hm⟩ := exists_mem_dimensionLocus (X := X) x
    have := (mem_degreeLocus_iff hm).1 hx.1
    have := (mem_degreeLocus_iff hm).1 hx.2
    exact (h (by omega)).elim

/-- The part of dimension `m` is the one of degree `-m` in `Ext` degree zero. -/
theorem degreePart_neg (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] (m : ℕ) :
    degreePart X (-(m : ℤ)) 0 =
      clopenProjection (differentialOperatorSheaf X) (isClosed_dimensionLocus' X m) :=
  clopenProjection_congr (Opens.ext (Set.ext fun x => by
    obtain ⟨d, hd⟩ := exists_mem_dimensionLocus (X := X) x
    refine (mem_degreeLocus_iff hd).trans ⟨fun h => ?_, fun h => ?_⟩
    · obtain rfl : d = m := by omega
      exact hd
    · rw [dimensionLocus_unique hd h]
      omega)) _ _

/-- The parts of the occurring dimensions are finitely many and add up to the identity. -/
theorem hasFiniteParts_degreePart {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [CompactSpace X.left] (O : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    HasFiniteParts (degreePart X) O := by
  obtain ⟨s, hs⟩ := exists_sum_clopenProjection_dimensionLocus O
  exact ⟨s, (Finset.sum_congr rfl fun m _ =>
    congrArg (fun p => NatTrans.app p O) (degreePart_neg X m)).trans hs⟩

section Degree

variable {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

attribute [local instance] SheafOfModules.hasExt

/-- The families of degree `e` are those fixed by the projections to the parts. -/
theorem mem_degreeClasses_iff_hasDegree {e : ℤ}
    {A M : SheafOfModules.{u} (differentialOperatorSheaf X)} {x : ∀ n, Ext A M n} :
    x ∈ degreeClasses e A M ↔ HasDegree (degreePart X) e x :=
  mem_degreeClasses_iff

/-- Families by codimension have finitely many degrees on a quasi-compact source. -/
theorem exists_finset_forall_notMem_eq_zero {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
    [CompactSpace X.left]
    (f : X ⟶ Y) {δ : ℕ} {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {L : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {x : ∀ n, Ext ((modulePullback f).obj M) L n} (hx : x ∈ codimensionClasses f δ M L) :
    ∃ s : Finset ℕ, ∀ n ∉ s, x n = 0 := by
  refine ⟨((finite_relativeDimensionPart_ne_bot f).preimage
    (f := fun n : ℕ => (δ : ℤ) + n) fun a _ b _ hab => by simpa using hab).toFinset, fun n hn =>
      eq_zero_of_codimensionLocus_eq_bot hx ?_⟩
  rw [codimensionLocus_eq_relativeDimensionPart]
  simpa using hn

end Degree

end SatakePackage.LanglandsSatake

end
