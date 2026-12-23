/-
Orientations of families of surfaces that can be glued.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Pullback
import Canon.Lemmas.StatementNotions.OpenModuli.Unions

/-!
# Theories of orientations of families of surfaces

The families of surfaces with orientations form a system with composites and unions as soon as the
orientations can be carried along isomorphisms and glued.  The structure of this file lists what is
needed, so that the systems can be built without the construction of the orientations.

## Main definitions

* `StatementNotions.OpenModuli.OrientationTheory`: orientations of families of surfaces, with the laws
  of their gluing.
-/

open ChainFactorization

universe u

namespace StatementNotions.OpenModuli

open SurfaceFamily

/-- Orientations of families of surfaces that can be carried along isomorphisms and glued. -/
structure OrientationTheory (L : Type u) where
  /-- The orientations of a family. -/
  Or : ∀ {α β : OpenClosedBoundary L} {n : ℕ}, SurfaceFamily α β n → Type
  /-- The degree of the line of a family. -/
  degree : ∀ {α β : OpenClosedBoundary L} {n : ℕ}, SurfaceFamily α β n → ℤ
  /-- The opposite orientation. -/
  neg : ∀ {α β n} {X : SurfaceFamily α β n}, Or X → Or X
  /-- The pullback along a map of vertices. -/
  comap : ∀ {α β m n} (θ : Fin (m + 1) → Fin (n + 1)) {X : SurfaceFamily α β n}, Or X →
    Or (X.comap θ)
  /-- An isomorphism carries one orientation to another. -/
  Carries : ∀ {α β n} {X Y : SurfaceFamily α β n},
    (ExtendedSimplex n → X.carrier → Y.carrier) → Or X → Or Y → Prop
  /-- The orientation of a surface that consists of an earlier and a later piece. -/
  Glues : ∀ {α β α' β' α'' β'' n} {X : SurfaceFamily α β n} {Y : SurfaceFamily α' β' n}
    {Z : SurfaceFamily α'' β'' n}, (ExtendedSimplex n → X.carrier → Z.carrier) →
      (ExtendedSimplex n → Y.carrier → Z.carrier) → Or X → Or Y → Or Z → Prop
  /-- The orientation of strips. -/
  one : ∀ {α β n} {e : BoundaryIso α β} {X : SurfaceFamily α β n}, IsStrip e X → Or X
  neg_neg : ∀ {α β n} {X : SurfaceFamily α β n} (a : Or X), neg (neg a) = a
  comap_neg : ∀ {α β m n} (θ : Fin (m + 1) → Fin (n + 1)) {X : SurfaceFamily α β n} (a : Or X),
    comap θ (neg a) = neg (comap θ a)
  exists_carries : ∀ {α β n} {X Y : SurfaceFamily α β n} {φ}, IsIso X Y φ → ∀ a,
    ∃ b : Or Y, Carries φ a b
  carries_refl : ∀ {α β n} {X : SurfaceFamily α β n} (a : Or X), Carries (fun _ x => x) a a
  eq_of_carries : ∀ {α β n} {X : SurfaceFamily α β n} {a b : Or X},
    Carries (fun _ x => x) a b → a = b
  carries_trans : ∀ {α β n} {X Y Z : SurfaceFamily α β n} {φ ψ} {a : Or X} {b : Or Y} {c : Or Z},
    IsIso X Y φ → IsIso Y Z ψ → Carries φ a b → Carries ψ b c → Carries (fun b => ψ b ∘ φ b) a c
  carries_symm : ∀ {α β n} {X Y : SurfaceFamily α β n} {φ ψ} {a : Or X} {b : Or Y},
    IsIso X Y φ → IsIso Y X ψ → (∀ b x, ψ b (φ b x) = x) → Carries φ a b → Carries ψ b a
  carries_neg : ∀ {α β n} {X Y : SurfaceFamily α β n} {φ} {a : Or X} {b : Or Y},
    Carries φ a b → Carries φ (neg a) (neg b)
  carries_comap : ∀ {α β m n} (θ : Fin (m + 1) → Fin (n + 1)) {X Y : SurfaceFamily α β n} {φ}
    {a : Or X} {b : Or Y}, IsIso X Y φ → Carries φ a b →
      Carries (fun b : ExtendedSimplex m => φ (ExtendedSimplex.map θ b)) (comap θ a) (comap θ b)
  comap_id : ∀ {α β n} {X : SurfaceFamily α β n} (a : Or X),
    Carries (X := X.comap id) (Y := X) (fun _ x => x) (comap id a) a
  comap_comp : ∀ {α β l m n} (η : Fin (m + 1) → Fin (n + 1)) (θ : Fin (l + 1) → Fin (m + 1))
    {X : SurfaceFamily α β n} (a : Or X),
    Carries (X := X.comap (η ∘ θ)) (Y := (X.comap η).comap θ) (fun _ x => x) (comap (η ∘ θ) a)
      (comap θ (comap η a))
  degree_isIso : ∀ {α β n} {X Y : SurfaceFamily α β n} {φ}, IsIso X Y φ → degree X = degree Y
  degree_comap : ∀ {α β m n} (θ : Fin (m + 1) → Fin (n + 1)) (X : SurfaceFamily α β n),
    degree (X.comap θ) = degree X
  glues_neg_left : ∀ {α β α' β' α'' β'' n} {X : SurfaceFamily α β n} {Y : SurfaceFamily α' β' n}
    {Z : SurfaceFamily α'' β'' n} {i j} {a : Or X} {b : Or Y} {c : Or Z},
    Glues i j a b c → Glues i j (neg a) b (neg c)
  glues_neg_right : ∀ {α β α' β' α'' β'' n} {X : SurfaceFamily α β n} {Y : SurfaceFamily α' β' n}
    {Z : SurfaceFamily α'' β'' n} {i j} {a : Or X} {b : Or Y} {c : Or Z},
    Glues i j a b c → Glues i j a (neg b) (neg c)
  -- composites
  glues_comap : ∀ {α β γ m n} (θ : Fin (m + 1) → Fin (n + 1)) {X : SurfaceFamily α β n}
    {Y : SurfaceFamily β γ n} {Z : SurfaceFamily α γ n} {i j} {a : Or X} {b : Or Y} {c : Or Z},
    IsComposite X Y Z i j → Glues i j a b c →
      Glues (fun b : ExtendedSimplex m => i (ExtendedSimplex.map θ b))
        (fun b : ExtendedSimplex m => j (ExtendedSimplex.map θ b)) (comap θ a) (comap θ b)
          (comap θ c)
  exists_glues : ∀ {α β γ n} {X : SurfaceFamily α β n} {Y : SurfaceFamily β γ n}
    {Z : SurfaceFamily α γ n} {i j}, IsComposite X Y Z i j → ∀ a b, ∃ c : Or Z, Glues i j a b c
  carries_of_glues : ∀ {α β γ n} {X X' : SurfaceFamily α β n} {Y Y' : SurfaceFamily β γ n}
    {Z Z' : SurfaceFamily α γ n} {i j i' j' φ ψ χ} {a : Or X} {b : Or Y} {c : Or Z} {a' : Or X'}
    {b' : Or Y'} {c' : Or Z'}, IsComposite X Y Z i j → IsComposite X' Y' Z' i' j' →
      IsIso X X' φ → IsIso Y Y' ψ → IsIso Z Z' χ → (∀ b x, χ b (i b x) = i' b (φ b x)) →
        (∀ b y, χ b (j b y) = j' b (ψ b y)) → Glues i j a b c → Glues i' j' a' b' c' →
          Carries φ a a' → Carries ψ b b' → Carries χ c c'
  degree_isComposite : ∀ {α β γ n} {X : SurfaceFamily α β n} {Y : SurfaceFamily β γ n}
    {Z : SurfaceFamily α γ n} {i j}, IsComposite X Y Z i j → Or X → Or Y →
      degree Z = degree Y + degree X
  assoc : ∀ {α β γ δ n} {X : SurfaceFamily α β n} {Y : SurfaceFamily β γ n}
    {Z : SurfaceFamily γ δ n} {V : SurfaceFamily α γ n} {W : SurfaceFamily β δ n}
    {T : SurfaceFamily α δ n} {i j k l p q m} {a : Or X} {b : Or Y} {c : Or Z} {v : Or V}
    {w : Or W} {t : Or T}, IsComposite X Y V i j → IsComposite V Z T k l → IsComposite Y Z W p q →
      IsComposite X W T (fun b => k b ∘ i b) m → (∀ b y, m b (p b y) = k b (j b y)) →
        (∀ b z, m b (q b z) = l b z) → Glues i j a b v → Glues k l v c t → Glues p q b c w →
          Glues (fun b => k b ∘ i b) m a w t
  -- unions: the second part is the earlier one
  glues_comap_union : ∀ {α α' β β' m n} (θ : Fin (m + 1) → Fin (n + 1)) {X : SurfaceFamily α α' n}
    {Y : SurfaceFamily β β' n} {Z : SurfaceFamily (α.union β) (α'.union β') n} {i j} {a : Or X}
    {b : Or Y} {c : Or Z}, IsUnion X Y Z i j → Glues j i b a c →
      Glues (fun b : ExtendedSimplex m => j (ExtendedSimplex.map θ b))
        (fun b : ExtendedSimplex m => i (ExtendedSimplex.map θ b)) (comap θ b) (comap θ a)
          (comap θ c)
  exists_glues_union : ∀ {α α' β β' n} {X : SurfaceFamily α α' n} {Y : SurfaceFamily β β' n}
    {Z : SurfaceFamily (α.union β) (α'.union β') n} {i j}, IsUnion X Y Z i j → ∀ a b,
      ∃ c : Or Z, Glues j i b a c
  carries_of_glues_union : ∀ {α α' β β' n} {X X' : SurfaceFamily α α' n}
    {Y Y' : SurfaceFamily β β' n} {Z Z' : SurfaceFamily (α.union β) (α'.union β') n}
    {i j i' j' φ ψ χ} {a : Or X} {b : Or Y} {c : Or Z} {a' : Or X'} {b' : Or Y'} {c' : Or Z'},
    IsUnion X Y Z i j → IsUnion X' Y' Z' i' j' → IsIso X X' φ → IsIso Y Y' ψ → IsIso Z Z' χ →
      (∀ b x, χ b (i b x) = i' b (φ b x)) → (∀ b y, χ b (j b y) = j' b (ψ b y)) →
        Glues j i b a c → Glues j' i' b' a' c' → Carries φ a a' → Carries ψ b b' → Carries χ c c'
  degree_isUnion : ∀ {α α' β β' n} {X : SurfaceFamily α α' n} {Y : SurfaceFamily β β' n}
    {Z : SurfaceFamily (α.union β) (α'.union β') n} {i j}, IsUnion X Y Z i j → Or X → Or Y →
      degree Z = degree X + degree Y
  interchange : ∀ {α α' α'' β β' β'' n} {X : SurfaceFamily α α' n} {Y : SurfaceFamily β β' n}
    {Z : SurfaceFamily (α.union β) (α'.union β') n} {X' : SurfaceFamily α' α'' n}
    {Y' : SurfaceFamily β' β'' n} {Z' : SurfaceFamily (α'.union β') (α''.union β'') n}
    {T : SurfaceFamily (α.union β) (α''.union β'') n} {V : SurfaceFamily α α'' n}
    {W : SurfaceFamily β β'' n} {i j i' j' k k' p p' q q' r s} {x : Or X} {y : Or Y} {z : Or Z}
    {x' : Or X'} {y' : Or Y'} {z' : Or Z'} {t : Or T} {v : Or V} {w : Or W},
    IsUnion X Y Z i j → IsUnion X' Y' Z' i' j' → IsComposite Z Z' T k k' →
      IsComposite X X' V p p' → IsComposite Y Y' W q q' → IsUnion V W T r s →
        (∀ b x, r b (p b x) = k b (i b x)) → (∀ b x, r b (p' b x) = k' b (i' b x)) →
          (∀ b y, s b (q b y) = k b (j b y)) → (∀ b y, s b (q' b y) = k' b (j' b y)) →
            Glues j i y x z → Glues j' i' y' x' z' → Glues k k' z z' t → Glues p p' x x' v →
              Glues q q' y y' w →
                Glues s r w v (if Even (degree Y' * degree X) then t else neg t)
  -- strips
  carries_one : ∀ {α β n} {e : BoundaryIso α β} {X Y : SurfaceFamily α β n} (hX : IsStrip e X)
    (hY : IsStrip e Y) {φ}, IsIso X Y φ → Carries φ (one hX) (one hY)
  comap_one : ∀ {α β m n} (θ : Fin (m + 1) → Fin (n + 1)) {e : BoundaryIso α β}
    {X : SurfaceFamily α β n} (hX : IsStrip e X), comap θ (one hX) = one (hX.comap θ)
  degree_isStrip : ∀ {α β n} {e : BoundaryIso α β} {X : SurfaceFamily α β n}, IsStrip e X →
    degree X = 0
  glues_one_right : ∀ {α β n} {X : SurfaceFamily α β n} {S : SurfaceFamily β β n}
    (hS : IsStrip (.refl β) S) {j}, IsComposite X S X (fun _ x => x) j → ∀ a : Or X,
      Glues (fun _ x => x) j a (one hS) a
  glues_one_left : ∀ {α β n} {X : SurfaceFamily α β n} {S : SurfaceFamily α α n}
    (hS : IsStrip (.refl α) S) {j}, IsComposite S X X j (fun _ x => x) → ∀ a : Or X,
      Glues j (fun _ x => x) (one hS) a a
  glues_one_one : ∀ {α β γ n} {e : BoundaryIso α β} {f : BoundaryIso β γ}
    {S : SurfaceFamily α β n} {T : SurfaceFamily β γ n} {Z : SurfaceFamily α γ n}
    (hS : IsStrip e S) (hT : IsStrip f T) (hZ : IsStrip (e.trans f) Z) {i j},
    IsComposite S T Z i j → Glues i j (one hS) (one hT) (one hZ)
  glues_one_one_union : ∀ {α α' β β' n} {e : BoundaryIso α α'} {f : BoundaryIso β β'}
    {S : SurfaceFamily α α' n} {T : SurfaceFamily β β' n}
    {Z : SurfaceFamily (α.union β) (α'.union β') n} (hS : IsStrip e S) (hT : IsStrip f T)
    (hZ : IsStrip (e.union f) Z) {i j}, IsUnion S T Z i j → Glues j i (one hT) (one hS) (one hZ)
  union_assoc : ∀ {α α' β β' γ γ' n} {X : SurfaceFamily α α' n} {Y : SurfaceFamily β β' n}
    {Z : SurfaceFamily (α.union β) (α'.union β') n} {U : SurfaceFamily γ γ' n}
    {V : SurfaceFamily ((α.union β).union γ) ((α'.union β').union γ') n}
    {A : SurfaceFamily ((α'.union β').union γ') (α'.union (β'.union γ')) n}
    {T : SurfaceFamily ((α.union β).union γ) (α'.union (β'.union γ')) n}
    {W : SurfaceFamily (β.union γ) (β'.union γ') n}
    {Q : SurfaceFamily (α.union (β.union γ)) (α'.union (β'.union γ')) n}
    {B : SurfaceFamily ((α.union β).union γ) (α.union (β.union γ)) n} {i j k l p q r s f g v m}
    {x : Or X} {y : Or Y} {z : Or Z} {u : Or U} {v₀ : Or V} {t : Or T} {w : Or W} {q₀ : Or Q},
    IsUnion X Y Z i j → IsUnion Z U V k l →
      ∀ hA : IsStrip (BoundaryIso.assoc α' β' γ') A, IsComposite V A T p q →
        IsUnion Y U W r s → IsUnion X W Q f g → ∀ hB : IsStrip (BoundaryIso.assoc α β γ) B,
          IsComposite B Q T v m → (∀ b x, m b (f b x) = p b (k b (i b x))) →
            (∀ b y, m b (g b (r b y)) = p b (k b (j b y))) →
              (∀ b u, m b (g b (s b u)) = p b (l b u)) → Glues j i y x z → Glues l k u z v₀ →
                Glues p q v₀ (one hA) t → Glues s r u y w → Glues g f w x q₀ →
                  Glues v m (one hB) q₀ t
  union_swap : ∀ {α α' β β' n} {X : SurfaceFamily α α' n} {Y : SurfaceFamily β β' n}
    {Z : SurfaceFamily (α.union β) (α'.union β') n}
    {A : SurfaceFamily (α'.union β') (β'.union α') n}
    {T : SurfaceFamily (α.union β) (β'.union α') n} {Q : SurfaceFamily (β.union α) (β'.union α') n}
    {B : SurfaceFamily (α.union β) (β.union α) n} {i j p q f g v m} {x : Or X} {y : Or Y} {z : Or Z}
    {t : Or T} {q₀ : Or Q},
    IsUnion X Y Z i j → ∀ hA : IsStrip (BoundaryIso.swap α' β') A, IsComposite Z A T p q →
      IsUnion Y X Q f g → ∀ hB : IsStrip (BoundaryIso.swap α β) B, IsComposite B Q T v m →
        (∀ b y, m b (f b y) = p b (j b y)) → (∀ b x, m b (g b x) = p b (i b x)) →
          Glues j i y x z → Glues p q z (one hA) t → Glues g f x y q₀ →
            Glues v m (one hB) q₀ (if Even (degree X * degree Y) then t else neg t)
  union_empty : ∀ {α β : OpenBoundary L} {n}
    {O : SurfaceFamily (OpenBoundary.empty L).1 (OpenBoundary.empty L).1 n}
    {X : SurfaceFamily α.1 β.1 n}
    {Z : SurfaceFamily ((OpenBoundary.empty L).union α).1 ((OpenBoundary.empty L).union β).1 n}
    {A : SurfaceFamily ((OpenBoundary.empty L).union β).1 β.1 n}
    {T : SurfaceFamily ((OpenBoundary.empty L).union α).1 β.1 n}
    {B : SurfaceFamily ((OpenBoundary.empty L).union α).1 α.1 n} {i j p q v} {x : Or X} {z : Or Z}
    {t : Or T}, ∀ hO : IsStrip (.refl _) O, IsUnion O X Z i j → ∀ hA : IsStrip β.emptyUnion A,
      IsComposite Z A T p q → ∀ hB : IsStrip α.emptyUnion B,
        IsComposite B X T v (fun b => p b ∘ j b) → Glues j i x (one hO) z →
          Glues p q z (one hA) t → Glues v (fun b => p b ∘ j b) (one hB) x t

end StatementNotions.OpenModuli
